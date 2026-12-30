import Lex.AIGovernance
import Lex.Accountability
import Lex.Adjudication
import Lex.Associations
import Lex.Axioms
import Lex.Bottlenecks
import Lex.Clauses.Qual.FeaturesAnnex
import Lex.Courts
import Lex.Cyberspace
import Lex.Education
import Lex.EducationII
import Lex.Elections
import Lex.Employment
import Lex.EqualityII
import Lex.Health
import Lex.IP
import Lex.IPII
import Lex.Intermediaries
import Lex.Lineages
import Lex.LongRun
import Lex.Majority
import Lex.MarketFailures
import Lex.Migrate.CyberspaceW
import Lex.Migrate.EmploymentW
import Lex.Migrate.HealthW
import Lex.Migrate.IntermediariesW
import Lex.Migrate.MarketFailuresTUW
import Lex.Migrate.MarketFailuresW
import Lex.Migrate.SecuritiesIIW
import Lex.Migrate.SecuritiesW
import Lex.Migrate.UtilitiesW
import Lex.NationalSecurity
import Lex.Regulation
import Lex.Resources
import Lex.DisclosureBoundedTransfers
import Lex.SecuritiesII
import Lex.SocialInsurance
import Lex.Space
import Lex.StatusLifts
import Lex.Torts
import Lex.Utilities

set_option linter.unusedVariables false

universe u_1 u_2 u_3 u_4 u_5 u_6

namespace Lex.Clauses.Qual.Annex

def E06_71_c1 : Prop :=
  ∀ (π g d e₁ e₂ : ℝ), 0 < Lex.SecuritiesII.approvalValue π g d e₁ e₂ ↔ (1 - π) * e₂ * d < π * (1 - e₁) * g

def E06_71_c2 : Prop :=
  ∀ (π g d e₁ e₂ : ℝ), π ≤ 1 → 0 ≤ d → e₂ ≤ 1 → Lex.SecuritiesII.approvalValue π g d e₁ 1 ≤ Lex.SecuritiesII.approvalValue π g d e₁ e₂

def E06_71 : Prop :=
  E06_71_c1 ∧ E06_71_c2

theorem E06_71_holds : E06_71 := by
  unfold E06_71
  exact ⟨(by unfold E06_71_c1; exact @Lex.SecuritiesII.approval_beats_ban_iff), (by unfold E06_71_c2; exact @Lex.SecuritiesII.self_approval_worse)⟩

def E06_72_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (lam : ℝ) (lM lD : C.Law) (v : C.State → ι → ℝ) (A : Finset ι), (C.Alloc G lM I base v fun s i => i ∈ A ∧ 0 < v s i) → (C.Alloc G lD I base v fun s i => 0 < v s i) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lM s b ≤ C.welfare lD s b) → C.CostlyTransfers G lam → 0 ≤ lam → lD ∈ C.feasible → (∀ (s : C.State), (lam - 1) * C.lossOf G lM lD s ≤ HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (0 < v s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated (i ∈ A ∧ 0 < v s i) (v s i))) → (∃ s, (lam - 1) * C.lossOf G lM lD s < HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (0 < v s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated (i ∈ A ∧ 0 < v s i) (v s i))) → ¬C.Justified lM

def E06_72_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lS lA : C.Law) (m : ℝ),
    lA ∈ C.feasible →
      C.Regressive lS lA m →
        (∃ s b, C.welfare lS s b < C.welfare lA s b) →
          (∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b = C.welfare lA s b) →
            (∀ (s : C.State), ∑ b ∈ G, C.chance b * (C.welfare lS s b - C.welfare lA s b) ≤ 0) → ¬C.Justified lS

def E06_72 : Prop :=
  E06_72_c1 ∧ E06_72_c2

theorem E06_72_holds : E06_72 := by
  unfold E06_72
  exact ⟨(by unfold E06_72_c1; exact @Lex.Migrate.SecuritiesW.merit_not_justified_W), (by unfold E06_72_c2; exact @Lex.SecuritiesII.shrouded_not_justified)⟩

def E06_73_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lam : ℝ) (lC lB : C.Law) (L : C.State → ℝ), C.Burns G lC lB L → C.CostlyTransfers G lam → 0 ≤ lam → lB ∈ C.feasible → (∀ (s : C.State), Max.max (lam - 1) 0 * C.lossOf G lC lB s ≤ L s) → (∃ s, Max.max (lam - 1) 0 * C.lossOf G lC lB s < L s) → ¬C.Justified lC

def E06_73_c2 : Prop :=
  ∀ (N R c : ℝ), 0 < N → R / N - c = 0 → N * c = R

def E06_73_c3 : Prop :=
  ∀ (lI lJ π J : ℝ), 0 < lI → 0 < lJ → 0 < π → 0 < J → 0 < Lex.SecuritiesII.bcsSpread lI lJ π J

def E06_73_c4 : Prop :=
  ∀ (lI lJ J : ℝ), Lex.SecuritiesII.bcsSpread lI lJ 0 J = 0

def E06_73_c5 : Prop :=
  ∀ (lI lJ π J : ℝ), 0 < lI → 0 ≤ lJ → 0 ≤ π → lI * Lex.SecuritiesII.bcsSpread lI lJ π J = lJ * π * (J - Lex.SecuritiesII.bcsSpread lI lJ π J)

def E06_73 : Prop :=
  E06_73_c1 ∧ E06_73_c2 ∧ E06_73_c3 ∧ E06_73_c4 ∧ E06_73_c5

theorem E06_73_holds : E06_73 := by
  unfold E06_73
  exact ⟨(by unfold E06_73_c1; exact @Lex.Migrate.SecuritiesIIW.race_not_justified_W), (by unfold E06_73_c2; exact @Lex.SecuritiesII.race_dissipates), (by unfold E06_73_c3; exact @Lex.SecuritiesII.bcs_spread_pos), (by unfold E06_73_c4; exact @Lex.SecuritiesII.batch_spread_zero), (by unfold E06_73_c5; exact @Lex.SecuritiesII.bcs_breakeven)⟩

def E06_74_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lRor lCap : C.Law) (x Wst e lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lCap ∈ C.feasible → C.Surplus G k0 lRor (x - Wst) → C.Surplus G k0 lCap (x - e) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lRor s b ≤ C.welfare lCap s b) → (∀ (s : C.State), C.lossOf G lRor lCap s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (Wst - e) → ¬C.Justified lRor

def E06_74_c2 : Prop :=
  ∀ (τ : Type) (s r : ℝ) (O K : τ → ℝ) (t₁ t₂ : τ), r < s → K t₁ < K t₂ → Lex.Utilities.rorProfit s r O K t₁ < Lex.Utilities.rorProfit s r O K t₂

def E06_74_c3 : Prop :=
  ∀ (τ : Type) (s r : ℝ) (O K : τ → ℝ) (T : Set τ) (ts : τ), r < s → (∀ t ∈ T, Lex.Utilities.rorProfit s r O K t ≤ Lex.Utilities.rorProfit s r O K ts) → ∀ t ∈ T, K t ≤ K ts

def E06_74_c4 : Prop :=
  ∀ (τ : Type) (s r : ℝ) (O K : τ → ℝ) (T : Set τ) (t₁ t₂ : τ), r < s → t₂ ∈ T → K t₁ < K t₂ → ¬∀ t ∈ T, Lex.Utilities.rorProfit s r O K t ≤ Lex.Utilities.rorProfit s r O K t₁

def E06_74_c5 : Prop :=
  ∀ (τ : Type) (s r : ℝ) (O K : τ → ℝ) (t₁ t₂ : τ), K t₁ = K t₂ → Lex.Utilities.rorProfit s r O K t₁ = Lex.Utilities.rorProfit s r O K t₂

def E06_74_c6 : Prop :=
  ∀ (Δ T k : ℝ), 0 < k → ¬Lex.Utilities.Invests 0 Δ T k

def E06_74_c7 : Prop :=
  ∀ (τ : Type) (R r : ℝ) (O K : τ → ℝ) (T : Set τ) (ts : τ), (∀ t ∈ T, Lex.Utilities.capProfit R r O K t ≤ Lex.Utilities.capProfit R r O K ts) ↔ ∀ t ∈ T, O ts + r * K ts ≤ O t + r * K t

def E06_74_c8 : Prop :=
  ∀ (σ Δ T k : ℝ), Lex.Utilities.Invests σ Δ T k ↔ k ≤ σ * Δ * T

def E06_74_c9 : Prop :=
  ∀ (σq π f : ℝ), 0 < σq - π * f ↔ π * f < σq

def E06_74_c10 : Prop :=
  ¬(Lex.Worlds.Gen3.allocC fun x => 0).Justified Lex.Utilities.Models.lRor ∧
    Lex.BadMinority (Lex.Worlds.Gen3.allocC fun x => 0)

def E06_74 : Prop :=
  E06_74_c1 ∧ E06_74_c2 ∧ E06_74_c3 ∧ E06_74_c4 ∧ E06_74_c5 ∧ E06_74_c6 ∧ E06_74_c7 ∧ E06_74_c8 ∧ E06_74_c9 ∧ E06_74_c10

theorem E06_74_holds : E06_74 := by
  unfold E06_74
  exact ⟨(by unfold E06_74_c1; exact @Lex.Migrate.UtilitiesW.ror_not_justified_W), (by unfold E06_74_c2; exact @Lex.Utilities.aj_bias), (by unfold E06_74_c3; exact @Lex.Utilities.aj_choice), (by unfold E06_74_c4; exact @Lex.Utilities.aj_inefficient), (by unfold E06_74_c5; exact @Lex.Utilities.ror_passes_costs), (by unfold E06_74_c6; exact @Lex.Utilities.ror_never_invests), (by unfold E06_74_c7; exact @Lex.Utilities.cap_minimizes_cost), (by unfold E06_74_c8; exact @Lex.Utilities.invests_iff), (by unfold E06_74_c9; exact @Lex.Utilities.quality_cut_iff), (by unfold E06_74_c10; exact @Lex.Utilities.Models.ror_consistent)⟩

def E06_75_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lCost lEcpr : C.Law) (x cE cI qE e lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lEcpr ∈ C.feasible → C.Surplus G k0 lCost (x - (cE - cI) * qE) → C.Surplus G k0 lEcpr (x - e) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lCost s b ≤ C.welfare lEcpr s b) → (∀ (s : C.State), C.lossOf G lCost lEcpr s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L ((cE - cI) * qE - e) → ¬C.Justified lCost

def E06_75_c2 : Prop :=
  ∀ (P cI a0 : ℝ), 0 < P - cI - a0 → cI < cI + (P - cI - a0) / 2 ∧ 0 ≤ P - a0 - (cI + (P - cI - a0) / 2)

def E06_75_c3 : Prop :=
  ∀ (m Q qE F : ℝ), m * Q = F → m * (Q - qE) - F = -(m * qE)

def E06_75_c4 : Prop :=
  ∀ (P cI cE : ℝ), 0 ≤ P - (P - cI) - cE ↔ cE ≤ cI

def E06_75_c5 : Prop :=
  ∀ (m Q qE F : ℝ), m * (Q - qE) + m * qE - F = m * Q - F

def E06_75_c6 : Prop :=
  ¬(Lex.Worlds.Gen3.allocC fun x => 0).Justified Lex.Utilities.Models.lCostA ∧ Lex.BadMinority (Lex.Worlds.Gen3.allocC fun x => 0)

def E06_75 : Prop :=
  E06_75_c1 ∧ E06_75_c2 ∧ E06_75_c3 ∧ E06_75_c4 ∧ E06_75_c5 ∧ E06_75_c6

theorem E06_75_holds : E06_75 := by
  unfold E06_75
  exact ⟨(by unfold E06_75_c1; exact @Lex.Migrate.UtilitiesW.costAccess_not_justified_W), (by unfold E06_75_c2; exact @Lex.Utilities.costAccess_admits_inefficient), (by unfold E06_75_c3; exact @Lex.Utilities.costAccess_deficit), (by unfold E06_75_c4; exact @Lex.Utilities.ecpr_admits_iff), (by unfold E06_75_c5; exact @Lex.Utilities.ecpr_funds_network), (by unfold E06_75_c6; exact @Lex.Utilities.Models.access_consistent)⟩

def E06_76_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lU lR : C.Law) (x Du Dr e lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lR ∈ C.feasible → C.Surplus G k0 lU (x - Du) → C.Surplus G k0 lR (x - Dr - e) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lU s b ≤ C.welfare lR s b) → (∀ (s : C.State), C.lossOf G lU lR s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (Du - Dr - e) → ¬C.Justified lU

def E06_76_c2 : Prop :=
  ∀ (ι : Type) (s : Finset ι) (q0 d m ms : ι → ℝ) (μ F : ℝ), 0 ≤ μ → (∀ i ∈ s, 0 ≤ d i) → (∀ i ∈ s, (1 + 2 * μ) * d i * ms i = μ * q0 i) → Lex.Utilities.rev s q0 d ms = F → F ≤ Lex.Utilities.rev s q0 d m → Lex.Utilities.dwl s d ms ≤ Lex.Utilities.dwl s d m

def E06_76_c3 : Prop :=
  ∀ (ι : Type) (s : Finset ι) (q0 d m ms : ι → ℝ) (μ F : ℝ), 0 ≤ μ → (∀ i ∈ s, 0 < d i) → (∀ i ∈ s, (1 + 2 * μ) * d i * ms i = μ * q0 i) → Lex.Utilities.rev s q0 d ms = F → F ≤ Lex.Utilities.rev s q0 d m → ∀ (j : ι), j ∈ s → m j ≠ ms j → Lex.Utilities.dwl s d ms < Lex.Utilities.dwl s d m

def E06_76_c4 : Prop :=
  ∀ (cI cE m : ℝ), cE < cI + m → ∃ p < cI + m, 0 < p - cE

def E06_76_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lX lD : C.Law) (x Dx k S e lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lD ∈ C.feasible → C.Surplus G k0 lX (x - Dx) → C.Surplus G k0 lD (x - (k * S + e)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lD s b) → (∀ (s : C.State), C.lossOf G lX lD s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (Dx - (k * S + e)) → ¬C.Justified lX

def E06_76_c6 : Prop :=
  LT.lt (α := ℝ) (∑ b : Lex.Worlds.Gen3.B3, Lex.Utilities.Models.wRam Bool.false 0 b) (∑ b : Lex.Worlds.Gen3.B3, Lex.Utilities.Models.wRam Bool.true 0 b) ∧ Lex.Utilities.Models.ramC.Justified Bool.false ∧ Lex.Utilities.Models.ramC.Justified Bool.true ∧ Lex.BadMinority Lex.Utilities.Models.ramC

def E06_76_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lR lU : C.Law) (m : ℝ),
    C.Regressive lR lU m → (∃ s b, C.welfare lR s b < C.welfare lU s b) → ¬C.Superior lR lU

def E06_76 : Prop :=
  E06_76_c1 ∧ E06_76_c2 ∧ E06_76_c3 ∧ E06_76_c4 ∧ E06_76_c5 ∧ E06_76_c6 ∧ E06_76_c7

theorem E06_76_holds : E06_76 := by
  unfold E06_76
  exact ⟨(by unfold E06_76_c1; exact @Lex.Migrate.UtilitiesW.uniform_markup_not_justified_W), (by unfold E06_76_c2; exact @Lex.Utilities.ramsey_optimal), (by unfold E06_76_c3; exact @Lex.Utilities.ramsey_strict), (by unfold E06_76_c4; exact @Lex.Utilities.cream_skim), (by unfold E06_76_c5; exact @Lex.Migrate.UtilitiesW.crossSubsidy_not_justified_W), (by unfold E06_76_c6; exact @Lex.Utilities.Models.ramsey_needs_transfers), (by unfold E06_76_c7; exact @Lex.Utilities.ramsey_not_superior_of_regressive)⟩

def E06_77_c1 : Prop :=
  ∀ (u : ℝ → ℝ) (Y : Set ℝ) (p σ x xc : ℝ), x ∈ Y → (∀ y ∈ Y, u y - p * y + σ * x ≤ u xc - p * xc + σ * x) → u x - (p - σ) * x ≤ u xc - p * xc + σ * x

def E06_77_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (N R : Finset W.Being) (lC lS : C.Law) (v c : ℝ), (∀ (s : C.State), ∀ b ∈ N, C.welfare lS s b = C.welfare lC s b + (v - c)) → (∀ (s : C.State), ∀ b ∈ R, b ∉ N → C.welfare lS s b = C.welfare lC s b - c) → (∀ (s : C.State), ∀ b ∉ N, b ∉ R → C.welfare lS s b = C.welfare lC s b) → v < c → 0 ≤ c → ∀ (b₀ : W.Being), b₀ ∈ N → ∀ (s₀ : C.State), lC ∈ C.feasible → ¬C.Justified lS

def E06_77 : Prop :=
  E06_77_c1 ∧ E06_77_c2

theorem E06_77_holds : E06_77 := by
  unfold E06_77
  exact ⟨(by unfold E06_77_c1; exact @Lex.Utilities.cash_weakly_better), (by unfold E06_77_c2; exact @Lex.SocialInsurance.screen_not_justified)⟩

def E06_78_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lP lV : C.Law) (v V c : ℝ), (∀ (s : C.State) (b : W.Being), C.welfare lP s b = v - V) → (∀ (s : C.State) (b : W.Being), C.welfare lV s b = v - c) → c < V → Nonempty C.State → C.ParetoBetter lV lP

def E06_78_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lP lV : C.Law) (v V c : ℝ), (∀ (s : C.State) (b : W.Being), C.welfare lP s b = v - V) → (∀ (s : C.State) (b : W.Being), C.welfare lV s b = v - c) → c < V → Nonempty C.State → lV ∈ C.feasible → ¬C.Efficient lP ∧ ¬C.Justified lP

def E06_78_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Lex.Concentration.Exposure C) (lP lV : C.Law) (v V H c : ℝ), (∀ (s : C.State) (b : W.Being), C.welfare lP s b = v - V) → E.Gives lV (v - c) (v - H) → H ≤ V → c ≤ V → (1 - E.p) * c + E.p * H < V → C.Superior lV lP

def E06_78_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (lP lV : C.Law) (b : W.Being) (x : W.Liberty), ¬C.free lP b x → I.lift lP b x = lV → lV ∈ C.feasible → (∀ᶠ (T : ℕ) in Filter.atTop, C.value T id lP ≤ C.value T id lV) → ¬C.WeighedFreedomStrict I.competent I.lift lP

def E06_78_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Lex.Concentration.Exposure C) (I : Lex.Institutions C) (t : ℝ) (lP lV : C.Law) (v V H c : ℝ), (∀ (s : C.State) (b : W.Being), C.welfare lP s b = v - V) → E.Gives lV (v - c) (v - H) → ∀ (b : W.Being) (x : W.Liberty), ¬C.free lP b x → I.lift lP b x = lV → lV ∈ C.feasible → (1 - E.p) * c + E.p * H < V → (∃ l' ∈ C.cascadeSuffering, C.WeighedFreedomStrict I.competent I.lift l') → lP ∉ C.Cascade I t

def E06_78_c6 : Prop :=
  ∀ (π δ H V c : ℝ), 0 < π * H → (c + π * (1 - δ) * H ≤ V ↔ 1 - (V - c) / (π * H) ≤ δ)

def E06_78_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Lex.Concentration.Exposure C) (lP lV : C.Law) (v V H c : ℝ), (∀ (s : C.State) (b : W.Being), C.welfare lP s b = v - V) → E.Gives lV (v - c) (v - H) → V < H → 0 < E.p → ¬C.Superior lV lP

def E06_78_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Lex.Concentration.Exposure C) (lP lV : C.Law) (v V H c : ℝ), (∀ (s : C.State) (b : W.Being), C.welfare lP s b = v - V) → E.Gives lV (v - c) (v - H) → lP ∈ C.feasible → lV ∈ C.feasible → (∀ l ∈ C.feasible, l = lP ∨ l = lV) → V < H → 0 < E.p → (1 - E.p) * c + E.p * H < V → C.Justified lP ∧ C.Justified lV

def E06_78 : Prop :=
  E06_78_c1 ∧ E06_78_c2 ∧ E06_78_c3 ∧ E06_78_c4 ∧ E06_78_c5 ∧ E06_78_c6 ∧ E06_78_c7 ∧ E06_78_c8

theorem E06_78_holds : E06_78 := by
  unfold E06_78
  exact ⟨(by unfold E06_78_c1; exact @Lex.Bottlenecks.verification_paretoBetter), (by unfold E06_78_c2; exact @Lex.Bottlenecks.prohibition_unnecessary), (by unfold E06_78_c3; exact @Lex.Bottlenecks.verification_every_chooser), (by unfold E06_78_c4; exact @Lex.Bottlenecks.prohibition_fails_weighing_strict), (by unfold E06_78_c5; exact @Lex.Bottlenecks.prohibition_out_of_cascade), (by unfold E06_78_c6; exact @Lex.Bottlenecks.detects_enough_iff), (by unfold E06_78_c7; exact @Lex.Bottlenecks.prohibition_maximin), (by unfold E06_78_c8; exact @Lex.Bottlenecks.verification_prohibition_open)⟩

def E06_79_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z : Lex.Catastrophe.Hazard C) (lV lP : C.Law) (g w z : ℝ), Lex.LongRun.Recurs Z → C.Continues → Lex.LongRun.Leaky Z lV g w → Lex.LongRun.Sure C lP z → w < z → w ≤ g → C.Superior lP lV

def E06_79_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z : Lex.Catastrophe.Hazard C) (lV lP : C.Law) (g w z : ℝ), Lex.LongRun.Recurs Z → C.Continues → Lex.LongRun.Leaky Z lV g w → Lex.LongRun.Sure C lP z → w < z → w ≤ g → lP ∈ C.feasible → ¬C.Justified lV

def E06_79_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z : Lex.Catastrophe.Hazard C) (lV lP : C.Law) (g w z p : ℝ), Lex.Catastrophe.Accumulates Z p → Monotone (Lex.Catastrophe.genW C) → Lex.LongRun.Leaky Z lV g w → Lex.LongRun.Sure C lP z → w ≤ g → ∀ (T : ℕ), (1 - p) * (g - w) ≤ p * (↑T + 1) * (z - w) → ∀ (φ : ℝ → ℝ), Lex.Chooser φ → C.value T φ lV ≤ C.value T φ lP

def E06_79_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z : Lex.Catastrophe.Hazard C) (ε : ℕ → ℝ), Lex.LongRun.FreshLeaks Z ε → ¬Summable ε → Lex.LongRun.Recurs Z

def E06_79_c5 : Prop :=
  ∀ (p : ℝ), 0 < p → ¬Summable fun (x : ℕ) => p

def E06_79_c6 : Prop :=
  ∀ (e : ℝ), 0 < e → ¬Summable fun (n : ℕ) => e / (↑n + 1)

def E06_79_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z : Lex.Catastrophe.Hazard C) (lV lP : C.Law) (g w z : ℝ), Lex.LongRun.Leaky Z lV g w → Lex.LongRun.Sure C lP z → z < g → (∃ s b, Z.after s b = Bool.false) → (∃ s b, Z.after s b = Bool.true) → (C.Superior lV lP ↔ z ≤ w)

def E06_79_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z : Lex.Catastrophe.Hazard C) (lV lP : C.Law) (g w z : ℝ), Lex.Catastrophe.Irreversible Z → ∀ (Q : ℝ), Filter.Tendsto Z.q Filter.atTop (nhds Q) → C.Continues → Lex.LongRun.Leaky Z lV g w → Lex.LongRun.Sure C lP z → w ≤ g → (g - z < Q * (g - w) → C.Superior lP lV) ∧ (Q * (g - w) < g - z → ¬C.Superior lP lV ∧ ∀ᶠ (T : ℕ) in Filter.atTop, C.value T id lP < C.value T id lV)

def E06_79_c9 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z : Lex.Catastrophe.Hazard C) (lV lP : C.Law) (g w z : ℝ) (ε : ℕ → ℝ), Lex.LongRun.LeakBound Z ε → Summable ε → Lex.LongRun.Leaky Z lV g w → Lex.LongRun.Sure C lP z → w ≤ g → (∑' (k : ℕ), ε k) * (g - w) < g - z → lV ∈ C.feasible → (∀ l ∈ C.feasible, l = lP ∨ l = lV) → C.Justified lV

def E06_79_c10 : Prop :=
  ∀ (e r : ℝ), 0 ≤ r → r < 1 → (Summable (α := ℝ) fun n => e * r ^ n) ∧ ∑' (n : ℕ), e * r ^ n = e / (1 - r)

def E06_79_c11 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z : Lex.Catastrophe.Hazard C) (lV : C.Law) (g w : ℝ) (Z' : Lex.Catastrophe.Hazard C) (lV' : C.Law), Lex.LongRun.Leaky Z lV g w → Lex.LongRun.Leaky Z' lV' g w → w < g → (∀ (n : ℕ), Z'.q n ≤ Z.q n) → (∃ n, 0 < Lex.Catastrophe.genW C n ∧ Z'.q n < Z.q n) → C.Superior lV' lV

def E06_79_c12 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z : Lex.Catastrophe.Hazard C) (ε : ℕ → ℝ) (σ : ℝ), Lex.LongRun.FreshLeaks Z ε → 0 < σ → (∀ (k : ℕ), σ ≤ ε k) → Lex.LongRun.Recurs Z

def E06_79_c13 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z : Lex.Catastrophe.Hazard C) (lV lP : C.Law) (g w z : ℝ) (ε : ℕ → ℝ) (σ : ℝ), Lex.LongRun.FreshLeaks Z ε → 0 < σ → (∀ (k : ℕ), σ ≤ ε k) → C.Continues → Lex.LongRun.Leaky Z lV g w → Lex.LongRun.Sure C lP z → w < z → w ≤ g → lP ∈ C.feasible → C.Superior lP lV ∧ ¬C.Justified lV

def E06_79 : Prop :=
  E06_79_c1 ∧ E06_79_c2 ∧ E06_79_c3 ∧ E06_79_c4 ∧ E06_79_c5 ∧ E06_79_c6 ∧ E06_79_c7 ∧ E06_79_c8 ∧ E06_79_c9 ∧ E06_79_c10 ∧ E06_79_c11 ∧ E06_79_c12 ∧ E06_79_c13

theorem E06_79_holds : E06_79 := by
  unfold E06_79
  exact ⟨(by unfold E06_79_c1; exact @Lex.LongRun.prohibition_superior), (by unfold E06_79_c2; exact @Lex.LongRun.verification_not_justified), (by unfold E06_79_c3; exact @Lex.LongRun.prefers_beyond), (by unfold E06_79_c4; exact @Lex.LongRun.FreshLeaks.recurs), (by unfold E06_79_c5; exact @Lex.LongRun.constant_leaks), (by unfold E06_79_c6; exact @Lex.LongRun.harmonic_leaks), (by unfold E06_79_c7; exact @Lex.LongRun.verification_superior_iff), (by unfold E06_79_c8; exact @Lex.LongRun.threshold), (by unfold E06_79_c9; exact @Lex.LongRun.justified_of_summable), (by unfold E06_79_c10; exact @Lex.LongRun.geometric_leaks), (by unfold E06_79_c11; exact @Lex.LongRun.fewer_leaks_superior), (by unfold E06_79_c12; exact @Lex.AIGovernance.fixed_evals_recur), (by unfold E06_79_c13; exact @Lex.AIGovernance.fixed_evals_rejected)⟩

def E06_80_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W), Lex.EqualRights.Premise C → ∀ (l : C.Law) (r : W.Right) (b b' : W.Being), W.capable b r → W.capable b' r → C.holds l b r → ¬C.holds l b' r → ¬C.Justified l

def E06_80_c2 : Prop :=
  ∀ (ι : Type) (I A : Finset ι), A ⊆ I → ∀ (g h : ι → ℝ), LE.le (α := ℝ) (∑ i ∈ A, (g i - h i)) (∑ i ∈ I with h i < g i, (g i - h i))

def E06_80_c3 : Prop :=
  ∀ (ι : Type) (I A : Finset ι), A ⊆ I → ∀ (g h : ι → ℝ) (i₀ : ι), i₀ ∈ A → g i₀ < h i₀ → LT.lt (α := ℝ) (∑ i ∈ A, (g i - h i)) (∑ i ∈ I with 0 < g i - h i, (g i - h i))

def E06_80_c4 : Prop :=
  ∀ (ι : Type) (I A : Finset ι), A ⊆ I → ∀ (g h : ι → ℝ) (i₀ : ι), i₀ ∈ I → i₀ ∉ A → h i₀ < g i₀ → LT.lt (α := ℝ) (∑ i ∈ A, (g i - h i)) (∑ i ∈ I with 0 < g i - h i, (g i - h i))

def E06_80_c5 : Prop :=
  Lex.EqualRights.Premise Lex.EqualRights.Worlds.NonRivalW.C ∧ ¬Lex.EqualRights.Worlds.NonRivalW.C.Justified {0}

def E06_80 : Prop :=
  E06_80_c1 ∧ E06_80_c2 ∧ E06_80_c3 ∧ E06_80_c4 ∧ E06_80_c5

theorem E06_80_holds : E06_80 := by
  unfold E06_80
  exact ⟨(by unfold E06_80_c1; exact @Lex.NationalSecurity.nationality_screen_not_justified), (by unfold E06_80_c2; exact @Lex.NationalSecurity.capability_screen_optimal), (by unfold E06_80_c3; exact @Lex.NationalSecurity.screen_lt_of_harmful), (by unfold E06_80_c4; exact @Lex.NationalSecurity.screen_lt_of_blocked), (by unfold E06_80_c5; exact @Lex.NationalSecurity.Models.screen_model)⟩

def E06_81_c1 : Prop :=
  ∀ (a x τc : ℝ), 0 < a → (τc ≤ a * x ↔ τc / a ≤ x)

def E06_81_c2 : Prop :=
  ∀ (a a' τc : ℝ), 0 < a → a ≤ a' → 0 ≤ τc → τc / a' ≤ τc / a

def E06_81_c3 : Prop :=
  ∀ (a : ℕ → ℝ),
    Filter.Tendsto a Filter.atTop Filter.atTop →
      ∀ (x τ₀ τc : ℝ), 0 < x → x < τ₀ → ∀ᶠ (n : ℕ) in Filter.atTop, x < τ₀ ∧ τc ≤ a n * x

def E06_81_c4 : Prop :=
  ∀ (ι : Type) [inst : DecidableEq ι] (U : Finset ι) (x c h : ι → ℝ) (p : ℝ),
    Lex.AIGovernance.NetRises x c h p →
      ∃ τ,
        ∀ (S : Finset ι), Lex.Bottlenecks.ctrlLoss U ({u ∈ U | τ ≤ x u}) c h p ≤ Lex.Bottlenecks.ctrlLoss U S c h p

def E06_81 : Prop :=
  E06_81_c1 ∧ E06_81_c2 ∧ E06_81_c3 ∧ E06_81_c4

theorem E06_81_holds : E06_81 := by
  unfold E06_81
  exact ⟨(by unfold E06_81_c1; exact @Lex.AIGovernance.in_class_iff), (by unfold E06_81_c2; exact @Lex.AIGovernance.compute_threshold_anti), (by unfold E06_81_c3; exact @Lex.AIGovernance.fixed_threshold_misses), (by unfold E06_81_c4; exact @Lex.AIGovernance.threshold_rule)⟩

def E06_82_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E₁ E₂ : Lex.Concentration.Exposure C) (l₁ l₂ : C.Law) (v H c : ℝ) (d e : W.Being) (att : C.State → Prop), E₁.Gives l₁ v (v - H) → E₂.Gives l₂ (v - c) (v - H) → (∀ (s : C.State) (b : W.Being), E₁.exposed s b ↔ att s ∧ C.bad s d) → (∀ (s : C.State) (b : W.Being), E₂.exposed s b ↔ att s ∧ C.bad s d ∧ C.bad s e) → Lex.AIGovernance.BadTogether C d e → 0 < c → E₁.p < 1 → C.Superior l₁ l₂

def E06_82_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E₁ E₂ : Lex.Concentration.Exposure C) (l₁ l₂ : C.Law) (v H c π p : ℝ), E₁.Gives l₁ v (v - H) → E₂.Gives l₂ (v - c) (v - H) → E₁.p = π * p → E₂.p = π * p ^ 2 → 0 ≤ c → c ≤ H → (1 - E₂.p) * c < π * (p * (1 - p)) * H → C.Superior l₂ l₁

def E06_82_c3 : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 → p ^ 2 < p

open scoped Classical in

def E06_82_c4 : Prop :=
  Lex.AIGovernance.BadTogether Lex.AIGovernance.Models.CR 0 0 ∧
    ∑ s ∈ Lex.AIGovernance.Models.CR.states with
          Lex.AIGovernance.Models.CR.bad s 0 ∧ Lex.AIGovernance.Models.CR.bad s 1,
          Lex.AIGovernance.Models.CR.prob s =
        0 ∧
      0 <
        ∑ s ∈ Lex.AIGovernance.Models.CR.states with Lex.AIGovernance.Models.CR.bad s 0,
          Lex.AIGovernance.Models.CR.prob s

def E06_82 : Prop :=
  E06_82_c1 ∧ E06_82_c2 ∧ E06_82_c3 ∧ E06_82_c4

theorem E06_82_holds : E06_82 := by
  unfold E06_82
  exact ⟨(by unfold E06_82_c1; exact @Lex.AIGovernance.self_evaluation_waste), (by unfold E06_82_c2; exact @Lex.AIGovernance.independent_evaluator_superior), (by unfold E06_82_c3; exact @Lex.AIGovernance.indep_slip_lt), (by unfold E06_82_c4; exact @Lex.AIGovernance.Models.evaluator_model)⟩

def E06_83_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z Z' : Lex.Catastrophe.Hazard C) (lR lC : C.Law) (gR gC w Q ρ : ℝ) (ε : ℕ → ℝ) (n₀ : ℕ), Lex.LongRun.OpenRelease Z ε ρ n₀ → C.Continues → Lex.LongRun.Leaky Z lR gR w → Lex.LongRun.Leaky Z' lC gC w → w ≤ gR → w < gC → (∀ (n : ℕ), Z'.q n ≤ Q) → Q < 1 → lC ∈ C.feasible → ¬C.Justified lR

def E06_83_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z Z' : Lex.Catastrophe.Hazard C) (lR lC : C.Law) (gR gC w Q ρ : ℝ) (ε : ℕ → ℝ) (n₀ : ℕ), Lex.LongRun.OpenRelease Z ε ρ n₀ → C.Continues → Lex.LongRun.Leaky Z lR gR w → Lex.LongRun.Leaky Z' lC gC w → w ≤ gR → w < gC → (∀ (n : ℕ), Z'.q n ≤ Q) → Q < 1 → C.Superior lC lR

def E06_83_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z Z' : Lex.Catastrophe.Hazard C) (lR lC : C.Law) (gR gC w Q : ℝ), Lex.LongRun.Recurs Z → C.Continues → Lex.LongRun.Leaky Z lR gR w → Lex.LongRun.Leaky Z' lC gC w → w ≤ gR → w < gC → (∀ (n : ℕ), Z'.q n ≤ Q) → Q < 1 → ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ᶠ (T : ℕ) in Filter.atTop, C.value T φ lR ≤ C.value T φ lC

def E06_83_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z Z' : Lex.Catastrophe.Hazard C) (lR lC : C.Law) (gR gC w Q : ℝ), Lex.LongRun.Recurs Z → C.Continues → Lex.LongRun.Leaky Z lR gR w → Lex.LongRun.Leaky Z' lC gC w → w ≤ gR → w < gC → (∀ (n : ℕ), Z'.q n ≤ Q) → Q < 1 → ∀ᶠ (T : ℕ) in Filter.atTop, C.value T id lR < C.value T id lC

def E06_83_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z : Lex.Catastrophe.Hazard C) (lR lP : C.Law) (gR w z ρ : ℝ) (ε : ℕ → ℝ) (n₀ : ℕ), Lex.LongRun.OpenRelease Z ε ρ n₀ → C.Continues → Lex.LongRun.Leaky Z lR gR w → Lex.LongRun.Sure C lP z → w < z → w ≤ gR → C.Superior lP lR

def E06_83_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lR lC : C.Law) (v : ℝ), (∀ (s : C.State) (b : W.Being), C.welfare lR s b = v) → (∀ (s : C.State) (b : W.Being), C.welfare lC s b ≤ v) → (∃ s b, C.welfare lC s b < v) → C.Superior lR lC

def E06_83_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lOff lCls : C.Law) (k t : W.Being), Lex.Speech.InterestedCensor C lOff lCls k t → Lex.Speech.DirectHarmOnly C lOff lCls t ∅ → C.Superior lCls lOff

def E06_83_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (k t : W.Being) (D : Set W.Being), C.Justified l → l' ∈ C.feasible → Lex.Speech.InterestedCensor C l l' k t → Lex.Speech.DirectHarmOnly C l l' t D → ∃ c ∈ D, c ≠ t ∧ ∃ φ, Lex.Chooser φ ∧ C.expect φ l' c < C.expect φ l c

def E06_83 : Prop :=
  E06_83_c1 ∧ E06_83_c2 ∧ E06_83_c3 ∧ E06_83_c4 ∧ E06_83_c5 ∧ E06_83_c6 ∧ E06_83_c7 ∧ E06_83_c8

theorem E06_83_holds : E06_83 := by
  unfold E06_83
  exact ⟨(by unfold E06_83_c1; exact @Lex.AIGovernance.release_not_justified), (by unfold E06_83_c2; exact @Lex.AIGovernance.controlled_access_superior), (by unfold E06_83_c3; exact @Lex.LongRun.dying_prefers_recurring), (by unfold E06_83_c4; exact @Lex.LongRun.dying_util_better), (by unfold E06_83_c5; exact @Lex.AIGovernance.release_vs_prohibition), (by unfold E06_83_c6; exact @Lex.AIGovernance.release_free_ordinary), (by unfold E06_83_c7; exact @Lex.AIGovernance.class_rule_superior), (by unfold E06_83_c8; exact @Lex.AIGovernance.restriction_protects)⟩

def E06_84_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z : Lex.Catastrophe.Hazard C) (lV lP : C.Law) (g w z : ℝ) (I : Lex.Institutions C) (t : ℝ) (N σ₀ r : ℝ), (Lex.LongRun.LeakBound Z fun k => N * σ₀ * r ^ k) → 0 ≤ r → r < 1 → Lex.LongRun.Leaky Z lV g w → Lex.LongRun.Sure C lP z → w ≤ g → N * σ₀ / (1 - r) * (g - w) < g - z → ∀ (b : W.Being) (x : W.Liberty), ¬C.free lP b x → I.lift lP b x = lV → lV ∈ C.feasible → (∃ l' ∈ C.cascadeSuffering, C.WeighedFreedomStrict I.competent I.lift l') → lP ∉ C.Cascade I t

def E06_84_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z : Lex.Catastrophe.Hazard C) (lV lP : C.Law) (g w z N σ₀ r : ℝ), (Lex.LongRun.LeakBound Z fun k => N * σ₀ * r ^ k) → 0 ≤ r → r < 1 → Lex.LongRun.Leaky Z lV g w → Lex.LongRun.Sure C lP z → w ≤ g → N * σ₀ / (1 - r) * (g - w) < g - z → lV ∈ C.feasible → (∀ l ∈ C.feasible, l = lP ∨ l = lV) → C.Justified lV

def E06_84_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z : Lex.Catastrophe.Hazard C) (lV lP : C.Law) (g w z : ℝ) (ε : ℕ → ℝ), Lex.LongRun.IndependentLeaks Z ε → C.Continues → Lex.LongRun.Leaky Z lV g w → Lex.LongRun.Sure C lP z → w < z → w ≤ g → lP ∈ C.feasible → lV ∈ C.feasible → (∀ l ∈ C.feasible, l = lP ∨ l = lV) → (¬Summable ε → C.Superior lP lV ∧ ¬C.Justified lV) ∧ (Summable ε → (∑' (k : ℕ), ε k) * (g - w) < g - z → C.Justified lV)

def E06_84_c4 : Prop :=
  ∀ (t : ℝ), Lex.AIGovernance.Models.gcon.Cascade Lex.AIGovernance.Models.gI t = {1}

def E06_84_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z : Lex.Catastrophe.Hazard C) (lV lP : C.Law) (g w z : ℝ), Lex.Catastrophe.Irreversible Z → ∀ (Q : ℝ), Filter.Tendsto Z.q Filter.atTop (nhds Q) → C.Continues → Lex.LongRun.Leaky Z lV g w → Lex.LongRun.Sure C lP z → w ≤ g → (g - z < Q * (g - w) → C.Superior lP lV) ∧ (Q * (g - w) < g - z → ¬C.Superior lP lV ∧ ∀ᶠ (T : ℕ) in Filter.atTop, C.value T id lP < C.value T id lV)

def E06_84 : Prop :=
  E06_84_c1 ∧ E06_84_c2 ∧ E06_84_c3 ∧ E06_84_c4 ∧ E06_84_c5

theorem E06_84_holds : E06_84 := by
  unfold E06_84
  exact ⟨(by unfold E06_84_c1; exact @Lex.AIGovernance.improving_evals_cascade), (by unfold E06_84_c2; exact @Lex.AIGovernance.improving_evals_justified), (by unfold E06_84_c3; exact @Lex.AIGovernance.stated_regime), (by unfold E06_84_c4; exact @Lex.AIGovernance.Models.release_cascade), (by unfold E06_84_c5; exact @Lex.LongRun.threshold)⟩

def E06_85_c1 : Prop :=
  ∀ (h : ℝ → ℝ), StrictMonoOn (β := ℝ) (fun x => h x / x) (Set.Ioc 0 1) → ∀ (k k' : ℕ), 0 < k → k < k' → ∀ (p : ℝ), 0 < p → ↑k' * (p * h (1 / ↑k')) < ↑k * (p * h (1 / ↑k))

def E06_85_c2 : Prop :=
  ∀ (a p : ℝ) (k : ℕ), 0 < k → ↑k * (p * (a * (1 / ↑k))) = p * a

def E06_85_c3 : Prop :=
  ∀ (h : ℝ → ℝ), StrictMonoOn (β := ℝ) (fun x => h x / x) (Set.Ioc 0 1) → ∀ (k' : ℕ), 1 < k' → ∀ (p : ℝ), 0 < p → ↑k' * (p * h (1 / ↑k')) < p * h 1

def E06_85_c4 : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 → ∀ (m : ℕ), p ^ (m + 1) < p ^ m

def E06_85_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E₁ E₂ : Lex.Concentration.Exposure C) (l₁ l₂ : C.Law) (v H c π p : ℝ), E₁.Gives l₁ v (v - H) → E₂.Gives l₂ (v - c) (v - H) → E₁.p = π * p → E₂.p = π * p ^ 2 → 0 ≤ c → c ≤ H → (1 - E₂.p) * c < π * (p * (1 - p)) * H → C.Superior l₂ l₁

def E06_85 : Prop :=
  E06_85_c1 ∧ E06_85_c2 ∧ E06_85_c3 ∧ E06_85_c4 ∧ E06_85_c5

theorem E06_85_holds : E06_85 := by
  unfold E06_85
  exact ⟨(by unfold E06_85_c1; exact @Lex.Bottlenecks.split_operators), (by unfold E06_85_c2; exact @Lex.Bottlenecks.linear_harm_split), (by unfold E06_85_c3; exact @Lex.Cyberspace.single_root_worse), (by unfold E06_85_c4; exact @Lex.Cyberspace.concurrence_slip), (by unfold E06_85_c5; exact @Lex.Cyberspace.root_verifier)⟩

def E06_86_c1 : Prop :=
  ∀ (X : Type) (inst : LinearOrder X) (inst_1 : OrderBot X) (c π : X → ℝ) (H : ℝ), StrictMono c → (∃ y, Lex.Torts.socialCost c π H y < Lex.Torts.socialCost c π H ⊥) → ∀ (x : X), Lex.Minimizes c x → ¬Lex.Torts.EfficientCare c π H x

def E06_86_c2 : Prop :=
  ∀ (X : Type) (inst : LinearOrder X) (inst_1 : OrderBot X) (c π : X → ℝ) (h : ℝ), StrictMono c → (∃ y, Lex.Torts.socialCost c π h y < Lex.Torts.socialCost c π h ⊥) → ∀ (x : X), Lex.Minimizes c x → ¬Lex.Torts.EfficientCare c π h x

def E06_86_c3 : Prop :=
  ∀ (X : Type) (inst : LinearOrder X) (c π : X → ℝ) (H : ℝ), Monotone c → Antitone π → 0 ≤ H → (∀ (x : X), 0 ≤ π x) → ∀ (xs : X), Lex.Torts.EfficientCare c π H xs → Lex.Minimizes (Lex.Torts.negCost c π H xs) xs ∧ ∀ (x : X), Lex.Minimizes (Lex.Torts.negCost c π H xs) x → Lex.Torts.EfficientCare c π H x

def E06_86_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (X : Type) (_inst : Nonempty C.State) (inst : LinearOrder X) (inst_1 : OrderBot X) (c π : X → ℝ) (H : ℝ) (x xs : X), StrictMono c → (∃ y, Lex.Torts.socialCost c π H y < Lex.Torts.socialCost c π H ⊥) → Lex.Minimizes c x → Lex.Torts.EfficientCare c π H xs → ∀ (G : Finset W.Being) (lN lL : C.Law) (κ : C.State → ℝ), C.SocialCost G lN lL κ (Lex.Torts.socialCost c π H x) (Lex.Torts.socialCost c π H xs) → C.BoundedTransfers G → lL ∈ C.feasible → ¬C.Justified lN

def E06_86_c5 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (H τ : ℝ), τ < 1 → 0 < H → ∀ (xA xs : X), Lex.Minimizes (Lex.Torts.cappedCost c π H (τ * H)) xA → Lex.Torts.EfficientCare c π H xs → π xs ≤ π xA

def E06_86_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (X : Type) (c π : X → ℝ) (H : ℝ) (xA xs : X) (G : Finset W.Being) (lL lS : C.Law) (κ : C.State → ℝ) (lam M : ℝ), C.SocialCost G lL lS κ (Lex.Torts.socialCost c π H xA) (Lex.Torts.socialCost c π H xs) → C.CostlyTransfers G lam → 0 ≤ lam → lS ∈ C.feasible → (∀ (s : C.State), C.lossOf G lL lS s ≤ M) → Max.max (lam - 1) 0 * M < Lex.Torts.socialCost c π H xA - Lex.Torts.socialCost c π H xs → ¬C.Justified lL

def E06_86_c7 : Prop :=
  ∀ (ρ a P d : ℝ), 0 ≤ ρ → ρ ≤ a → Lex.Cyberspace.exposure ρ a P P ≤ Lex.Cyberspace.exposure ρ a P d

def E06_86_c8 : Prop :=
  ∀ (ρ a P N : ℝ), 0 < ρ → P < N → Lex.Cyberspace.exposure ρ a P P < ρ * N

def E06_86 : Prop :=
  E06_86_c1 ∧ E06_86_c2 ∧ E06_86_c3 ∧ E06_86_c4 ∧ E06_86_c5 ∧ E06_86_c6 ∧ E06_86_c7 ∧ E06_86_c8

theorem E06_86_holds : E06_86 := by
  unfold E06_86
  exact ⟨(by unfold E06_86_c1; exact @Lex.Cyberspace.insecure_without_liability), (by unfold E06_86_c2; exact @Lex.Torts.none_inefficient), (by unfold E06_86_c3; exact @Lex.Cyberspace.negligence_secures), (by unfold E06_86_c4; exact @Lex.StatusLifts.no_liability_rejected_bt), (by unfold E06_86_c5; exact @Lex.Cyberspace.untraceable_underdeters), (by unfold E06_86_c6; exact @Lex.Migrate.CyberspaceW.standard_beats_liability_W), (by unfold E06_86_c7; exact @Lex.Cyberspace.cvd_optimal), (by unfold E06_86_c8; exact @Lex.Cyberspace.research_lowers_exposure)⟩

def E06_87_c1 : Prop :=
  ∀ (ι : Type) (U S : Finset ι), S ⊆ U → ∀ (g c : ι → ℝ) (k : ℝ), LE.le (α := ℝ) (∑ i ∈ S, (g i - k * c i)) (∑ i ∈ U with 0 ≤ g i - k * c i, (g i - k * c i))

def E06_87_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (lS lP : C.Law) (κ : C.State → ℝ)
    (ι : Type) (U S : Finset ι) (g c : ι → ℝ) (k lam M : ℝ),
    C.CostlyTransfers G lam →
      0 ≤ lam →
        lP ∈ C.feasible →
          (∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b ≤ C.welfare lP s b) →
            (∀ (s : C.State), C.total G lS s = κ s + ∑ j ∈ S, (g j - k * c j)) →
              (∀ (s : C.State), C.total G lP s = κ s + ∑ j ∈ U with 0 ≤ g j - k * c j, (g j - k * c j)) →
                (∀ (s : C.State), C.lossOf G lS lP s ≤ M) →
                  Max.max (lam - 1) 0 * M <
                      ∑ j ∈ U with 0 ≤ g j - k * c j, (g j - k * c j) - ∑ j ∈ S, (g j - k * c j) →
                    ¬C.Justified lS

def E06_87_c3 : Prop :=
  ∀ (ι : Type) (U S : Finset ι), S ⊆ U → ∀ (f : ι → ℝ), ∑ i ∈ S, f i ≤ ∑ i ∈ U with 0 ≤ f i, f i

def E06_87_c4 : Prop :=
  ∀ (ι : Type) (inst : DecidableEq ι) (S : Finset ι) (i : ι), i ∉ S → ∀ (g c : ι → ℝ) (k : ℝ), 0 < g i - k * c i → LT.lt (α := ℝ) (∑ j ∈ S, (g j - k * c j)) (∑ j ∈ Insert.insert i S, (g j - k * c j))

def E06_87_c5 : Prop :=
  ∀ (ι : Type) (inst : DecidableEq ι) (S : Finset ι) (i : ι), i ∈ S → ∀ (g c : ι → ℝ) (k : ℝ), g i - k * c i < 0 → LT.lt (α := ℝ) (∑ j ∈ S, (g j - k * c j)) (∑ j ∈ S.erase i, (g j - k * c j))

def E06_87_c6 : Prop :=
  ∀ (σ a s k c : ℝ), 0 ≤ σ → 0 ≤ a → k * c ≤ s → 0 ≤ σ * a + s - k * c

def E06_87 : Prop :=
  E06_87_c1 ∧ E06_87_c2 ∧ E06_87_c3 ∧ E06_87_c4 ∧ E06_87_c5 ∧ E06_87_c6

theorem E06_87_holds : E06_87 := by
  unfold E06_87
  exact ⟨(by unfold E06_87_c1; exact @Lex.Health.package_optimal), (by unfold E06_87_c2; exact @Lex.Migrate.HealthW.omission_not_justified_W), (by unfold E06_87_c3; exact @Lex.threshold_optimal), (by unfold E06_87_c4; exact @Lex.Health.package_add), (by unfold E06_87_c5; exact @Lex.Health.package_drop), (by unfold E06_87_c6; exact @Lex.Health.inPackage_of_relief)⟩

def E06_88_c1 : Prop :=
  ∀ (α k m : ℝ), 0 < α → 0 < m → k - m / (2 * α) < k ∧ Lex.Health.Recommends α (k - m / (2 * α)) k m

def E06_88_c2 : Prop :=
  ∀ (α k m : ℝ), 0 < α → m < 0 → k < k + -m / (2 * α) ∧ ¬Lex.Health.Recommends α (k + -m / (2 * α)) k m

def E06_88_c3 : Prop :=
  ∀ (α v k : ℝ), 0 < α → (Lex.Health.Recommends α v k 0 ↔ k ≤ v)

def E06_88 : Prop :=
  E06_88_c1 ∧ E06_88_c2 ∧ E06_88_c3

theorem E06_88_holds : E06_88 := by
  unfold E06_88
  exact ⟨(by unfold E06_88_c1; exact @Lex.Health.induced_demand), (by unfold E06_88_c2; exact @Lex.Health.capitation_withholds), (by unfold E06_88_c3; exact @Lex.Health.neutral_aligns)⟩

def E06_89_c1 : Prop :=
  ∀ (ι : Type) (U : Finset ι) (r : ι → ℝ) (P P' : ℝ), P ≤ P' → {i ∈ U | r i ≤ P} ⊆ {i ∈ U | r i ≤ P'} ∧ {i ∈ U | r i ≤ P}.card ≤ {i ∈ U | r i ≤ P'}.card

def E06_89_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (z : W.Liberty), ¬C.free l b z → lift l b z ∈ C.feasible → Lex.Lineages.ProtectsNoOne C compt l (lift l b z) b → ¬C.WeighedFreedomStrict compt lift l ∧ ¬C.ExAnteFreedomStrict compt lift l

def E06_89_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (l : C.Law) (b : W.Being) (z : W.Liberty),
    ¬C.free l b z →
      I.lift l b z ∈ C.feasible →
        Lex.Lineages.ProtectsNoOne C I.competent l (I.lift l b z) b →
          (C.PaternalismRules I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty →
            l ∉ C.Order I t bySurrender irreversible

def E06_89 : Prop :=
  E06_89_c1 ∧ E06_89_c2 ∧ E06_89_c3

theorem E06_89_holds : E06_89 := by
  unfold E06_89
  exact ⟨(by unfold E06_89_c1; exact @Lex.Health.paidSupply_mono), (by unfold E06_89_c2; exact @Lex.Lineages.ban_fails), (by unfold E06_89_c3; exact @Lex.Lineages.ban_not_in_order)⟩

def E06_90_c1 : Prop :=
  ∀ (g κ : ℝ), 0 ≤ κ → κ < g → -κ ≤ g

def E06_90 : Prop :=
  E06_90_c1

theorem E06_90_holds : E06_90 := by
  unfold E06_90
  exact (by unfold E06_90_c1; exact @Lex.SocialInsurance.optIn_imp_optOut)

def E06_91_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty), ¬C.free l b x → lift l b x ∈ C.feasible → (∀ (s : C.State), compt s b) → (∀ (s : C.State) (c : W.Being), c ≠ b → C.welfare (lift l b x) s c = C.welfare l s c) → ¬C.ExAnteFreedomStrict compt lift l

def E06_91_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty),
    ¬C.free l b x →
      lift l b x ∈ C.feasible →
        (∀ (s : C.State), compt s b) →
          (∀ (s : C.State) (c : W.Being), c ≠ b → C.welfare (lift l b x) s c = C.welfare l s c) →
            ¬C.ExAnteFreedomStrict compt lift l

def E06_91_c3 : Prop :=
  ∀ (ι : Type) (U : Finset ι) (b : ι → ℝ) (c e : ℝ), {i ∈ U | c ≤ b i + e} = {i ∈ U | 0 ≤ b i + e - c}

def E06_91 : Prop :=
  E06_91_c1 ∧ E06_91_c2 ∧ E06_91_c3

theorem E06_91_holds : E06_91 := by
  unfold E06_91
  exact ⟨(by unfold E06_91_c1; exact @Lex.Health.selfProtecting_mandate_breaks_rule), (by unfold E06_91_c2; exact @Lex.Contract.selfMandate_breaks_rule), (by unfold E06_91_c3; exact @Lex.Health.subsidy_implements)⟩

def E06_92_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lI lQ : C.Law), lI ∈ C.feasible → (∀ (s : C.State) (b : W.Being), C.welfare lQ s b ≤ C.welfare lI s b) → (∃ s b, C.welfare lQ s b < C.welfare lI s b) → C.Superior lI lQ ∧ ¬C.Justified lQ

def E06_92_c2 : Prop :=
  ∀ (k d h n : ℝ), k < n → 0 < d → Lex.Health.costIsolate 1 k d h < Lex.Health.costQuarantine n d

def E06_92_c3 : Prop :=
  ∀ (k d h n : ℝ), k ≤ n → 0 ≤ d → ¬Lex.Health.costQuarantine n d < Lex.Health.costIsolate 1 k d h

def E06_92_c4 : Prop :=
  ∀ (σ k d h n : ℝ), Lex.Health.costQuarantine n d < Lex.Health.costIsolate σ k d h ↔ (n - σ * k) * d < (1 - σ) * k * h

def E06_92 : Prop :=
  E06_92_c1 ∧ E06_92_c2 ∧ E06_92_c3 ∧ E06_92_c4

theorem E06_92_holds : E06_92 := by
  unfold E06_92
  exact ⟨(by unfold E06_92_c1; exact @Lex.Health.quarantine_not_justified), (by unfold E06_92_c2; exact @Lex.Health.isolation_strict), (by unfold E06_92_c3; exact @Lex.Health.isolation_of_perfect_test), (by unfold E06_92_c4; exact @Lex.Health.quarantine_better_iff)⟩

def E06_93_c1 : Prop :=
  ∀ (u : ℝ → ℝ), ConcaveOn ℝ Set.univ u → ∀ (w d p : ℝ), 0 ≤ p → p ≤ 1 → (1 - p) * u w + p * u (w - d) ≤ u (w - p * d)

def E06_93_c2 : Prop :=
  ∀ (d comp πF : ℝ), -πF ≤ -d + comp ↔ d - comp ≤ πF

def E06_93_c3 : Prop :=
  ∀ (d πF : ℝ), 0 ≤ πF → -πF ≤ -d + d

def E06_93_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (report hide : C.Action) (d comp πF : ℝ), W.actor b → C.selfish s b → C.payoffIf l s b report = -d + comp → C.payoffIf l s b hide = -πF → πF < d - comp → C.act l s b ≠ report

def E06_93 : Prop :=
  E06_93_c1 ∧ E06_93_c2 ∧ E06_93_c3 ∧ E06_93_c4

theorem E06_93_holds : E06_93 := by
  unfold E06_93
  exact ⟨(by unfold E06_93_c1; exact @Lex.Health.compensation_preferred), (by unfold E06_93_c2; exact @Lex.Health.reports_iff), (by unfold E06_93_c3; exact @Lex.Health.full_compensation_reports), (by unfold E06_93_c4; exact @Lex.Health.hides_of_uncompensated)⟩

def E06_94_c1 : Prop :=
  ∀ (A K D : ℝ), 0 < K → D ≠ A / K → Lex.Accountability.emValue A K D < Lex.Accountability.emValue A K (A / K)

def E06_94_c2 : Prop :=
  ∀ (p H c : ℝ), Lex.Accountability.renewLoss p H c 1 < Lex.Accountability.renewLoss p H c 0 ↔ c < p * (1 - p) * H

def E06_94_c3 : Prop :=
  ∀ (A K D : ℝ), 0 < K → D ≠ A / K → Lex.Accountability.emValue A K D < Lex.Accountability.emValue A K (A / K)

def E06_94_c4 : Prop :=
  ∀ (p H c : ℝ), Lex.Accountability.renewLoss p H c 1 < Lex.Accountability.renewLoss p H c 0 ↔ c < p * (1 - p) * H

def E06_94_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lR : C.Law) (o d : W.Being) (E : C.State → Prop) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ), C.Derogation lD lR o d E G A hon → ∀ (lo hi : ℝ), C.Banded lD lR lo hi → lo < hi → C.honestE o E hon < C.abuseMass o d E * A → C.Superior lR lD

def E06_94 : Prop :=
  E06_94_c1 ∧ E06_94_c2 ∧ E06_94_c3 ∧ E06_94_c4 ∧ E06_94_c5

theorem E06_94_holds : E06_94 := by
  unfold E06_94
  exact ⟨(by unfold E06_94_c1; exact @Lex.Health.pandemicPowers_sunset), (by unfold E06_94_c2; exact @Lex.Health.pandemicRenewal_by_other), (by unfold E06_94_c3; exact @Lex.Accountability.sunset_strict), (by unfold E06_94_c4; exact @Lex.Accountability.renew_by_other_iff), (by unfold E06_94_c5; exact @Lex.Contract.Derogation.rule_superior)⟩

def E06_95_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lI lF : C.Law) (m : ℝ), lI ∈ C.feasible → C.Regressive lF lI m → (∃ s b, C.welfare lF s b < C.welfare lI s b) → (∀ᶠ (T : ℕ) in Filter.atTop, C.netGain lF lI T ≤ 0) → ¬C.Justified lF

def E06_95_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (N Gr : Finset W.Being) (lI lF : C.Law) (τ c m : ℝ), (∀ (s : C.State), ∀ b ∈ N, C.welfare lI s b = C.welfare lF s b + τ) → (∀ (s : C.State), ∀ b ∈ Gr, b ∉ N → C.welfare lI s b = C.welfare lF s b - c) → (∀ (s : C.State), ∀ b ∉ N, b ∉ Gr → C.welfare lI s b = C.welfare lF s b) → 0 ≤ τ → 0 ≤ c → (∀ (s : C.State), ∀ b ∈ N, C.welfare lI s b ≤ m) → (∀ (s : C.State), ∀ b ∈ Gr, b ∉ N → m ≤ C.welfare lI s b) → C.Regressive lF lI m

def E06_95_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (m : ℝ), C.Regressive l l' m → (∃ s b, C.welfare l s b < C.welfare l' s b) → (C.Superior l' l ↔ ∀ᶠ (T : ℕ) in Filter.atTop, C.netGain l l' T ≤ 0)

def E06_95 : Prop :=
  E06_95_c1 ∧ E06_95_c2 ∧ E06_95_c3

theorem E06_95_holds : E06_95 := by
  unfold E06_95
  exact ⟨(by unfold E06_95_c1; exact @Lex.Education.freeTuition_not_justified), (by unfold E06_95_c2; exact @Lex.Education.freeTuition_regressive), (by unfold E06_95_c3; exact @Lex.Contract.superior_iff_of_regressive)⟩

def E06_96_c1 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (p q yL yH K θ : ℝ), 0 ≤ p → 0 ≤ q → 0 < p + q → yL ≤ yH → 0 ≤ θ → θ ≤ 1 → θ * (p * yL + q * yH) = (p + q) * K → p * φ (yL - K) + q * φ (yH - K) ≤ p * φ ((1 - θ) * yL) + q * φ ((1 - θ) * yH)

def E06_96_c2 : Prop :=
  ∀ (φ : ℝ → ℝ), Monotone φ → StrictConcaveOn ℝ Set.univ φ → ∀ (p q yL yH K θ : ℝ), 0 < p → 0 < q → yL < yH → 0 < θ → θ < 1 → θ * (p * yL + q * yH) = (p + q) * K → p * φ (yL - K) + q * φ (yH - K) < p * φ ((1 - θ) * yL) + q * φ ((1 - θ) * yH)

def E06_96 : Prop :=
  E06_96_c1 ∧ E06_96_c2

theorem E06_96_holds : E06_96 := by
  unfold E06_96
  exact ⟨(by unfold E06_96_c1; exact @Lex.Education.icl_ge_mortgage), (by unfold E06_96_c2; exact @Lex.Education.icl_gt_mortgage)⟩

def E06_97_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (k t : W.Being) (lF lE : C.Law), C.GuardianCheck k t lF lE → W.actor k → lE ∈ C.feasible → ¬C.Justified lF

def E06_97_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (k t : W.Being) (lF lE : C.Law), C.GuardianCheck k t lF lE → W.actor k → C.Superior lE lF

def E06_97_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being), (∀ (s : C.State), ¬compt s b) → ∀ (φ : ℝ → ℝ), Lex.Chooser φ → (∀ᶠ (T : ℕ) in Filter.atTop, C.value T φ l' < C.value T φ l) → ¬C.PrefersP (C.judged compt l l' b) (C.welfare l)

def E06_97_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty), (∀ (s : C.State), compt s b) → ¬C.free l b x → lift l b x ∈ C.feasible → (∀ (s : C.State) (c : W.Being), c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c) → (∃ s, C.welfare l s b < C.welfare (lift l b x) s b) → ¬C.ExAnteFreedom compt lift l

def E06_97 : Prop :=
  E06_97_c1 ∧ E06_97_c2 ∧ E06_97_c3 ∧ E06_97_c4

theorem E06_97_holds : E06_97 := by
  unfold E06_97
  exact ⟨(by unfold E06_97_c1; exact @Lex.Education.parentalAbsolute_not_justified), (by unfold E06_97_c2; exact @Lex.Education.compulsory_superior), (by unfold E06_97_c3; exact @Lex.Education.compulsory_not_paternalism), (by unfold E06_97_c4; exact @Lex.Education.compulsion_ends_with_capacity)⟩

def E06_98_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lP lB : C.Law) (v : ℝ), C.Pool G lP lB v → ∀ (s₀ : C.State) (b₀ : W.Being), b₀ ∈ G → C.welfare lP s₀ b₀ < v → C.Superior lB lP

def E06_98_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lP lB : C.Law) (v : ℝ), C.Pool G lP lB v → ∀ (s₀ : C.State) (b₀ : W.Being), b₀ ∈ G → C.welfare lP s₀ b₀ < v → lB ∈ C.feasible → ¬C.Justified lP

def E06_98_c3 : Prop :=
  ∀ (f : ℝ → ℝ), ConcaveOn ℝ Set.univ f → ∀ (a b : ℝ), f a + f b ≤ 2 * f ((a + b) / 2)

def E06_98_c4 : Prop :=
  ∀ (R w : ℝ), Lex.Education.netReturn R R - Lex.Education.netReturn R w = (R - w) ^ 2 / 2

def E06_98 : Prop :=
  E06_98_c1 ∧ E06_98_c2 ∧ E06_98_c3 ∧ E06_98_c4

theorem E06_98_holds : E06_98 := by
  unfold E06_98
  exact ⟨(by unfold E06_98_c1; exact @Lex.Education.basic_education_superior), (by unfold E06_98_c2; exact @Lex.Education.private_not_justified), (by unfold E06_98_c3; exact @Lex.Education.equal_split), (by unfold E06_98_c4; exact @Lex.Education.loury_loss)⟩

def E06_99_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lO lS : C.Law) (m : ℝ), lO ∈ C.feasible → C.Regressive lS lO m → (∃ s b, C.welfare lS s b < C.welfare lO s b) → (∀ᶠ (T : ℕ) in Filter.atTop, C.netGain lS lO T ≤ 0) → ¬C.Justified lS

def E06_99_c2 : Prop :=
  ∀ (aH aL β : ℝ), 0 < β → aL < aH → aL + β * aL < aL + β * ((aH + aL) / 2)

def E06_99_c3 : Prop :=
  ∀ (aH aL β : ℝ), 0 < β → aL < aH → aH + β * ((aH + aL) / 2) < aH + β * aH

def E06_99_c4 : Prop :=
  ∀ (aH aL β : ℝ), aH + β * ((aH + aL) / 2) + (aL + β * ((aH + aL) / 2)) = aH + β * aH + (aL + β * aL)

def E06_99 : Prop :=
  E06_99_c1 ∧ E06_99_c2 ∧ E06_99_c3 ∧ E06_99_c4

theorem E06_99_holds : E06_99 := by
  unfold E06_99
  exact ⟨(by unfold E06_99_c1; exact @Lex.Education.selection_not_justified), (by unfold E06_99_c2; exact @Lex.Education.sorting_hurts_low), (by unfold E06_99_c3; exact @Lex.Education.sorting_helps_high), (by unfold E06_99_c4; exact @Lex.Education.peer_total)⟩

open scoped Classical in

def E06_100_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lV lP : C.Law) (base : W.Being → ℝ) (m : ℝ)
    (y : C.State → ℝ),
    C.Regulation G lV lP base m y →
      C.Justified lP →
        lV ∈ C.feasible →
          G.Nonempty →
            ∀ (r : W.Being) (Sstar Rgood Rbad : ℝ),
              (∀ (s : C.State), ¬C.bad s r → y s = Sstar - Rgood) →
                (∀ (s : C.State), C.bad s r → y s = Sstar - Rbad) →
                  (∑ s ∈ C.states with C.bad s r, C.prob s) * Rbad +
                      (∑ s ∈ C.states with ¬C.bad s r, C.prob s) * Rgood ≤
                    (∑ s ∈ C.states, C.prob s) * (Sstar - m)

def E06_100_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lV lP : C.Law) (base : W.Being → ℝ) (m : ℝ) (y : C.State → ℝ), C.Regulation G lV lP base m y → C.Justified lP → lV ∈ C.feasible → G.Nonempty → ∀ (r : W.Being), W.actor r → ∀ (Sstar : ℝ), (∀ (s : C.State), y s ≤ Sstar) → (∀ (s : C.State), C.bad s r → y s < Sstar) → m < Sstar

def E06_100 : Prop :=
  E06_100_c1 ∧ E06_100_c2

theorem E06_100_holds : E06_100 := by
  unfold E06_100
  exact ⟨(by unfold E06_100_c1; exact @Lex.Education.provision_capture_test), (by unfold E06_100_c2; exact @Lex.Education.provision_needs_failure)⟩

def E06_101_c1 : Prop :=
  ∀ (e : ℕ → ℝ) (K : ℕ), 0 < K → (∀ (k : ℕ), K ≤ k → Lex.Adjudication.termErr e K < e k) → ∀ (n : ℕ), Lex.Adjudication.termErr e K < Lex.Adjudication.termErr e (K + n + 1)

def E06_101_c2 : Prop :=
  ∀ (e : ℕ → ℝ) (K : ℕ), 0 < K → (∀ (k : ℕ), K ≤ k → Lex.Adjudication.termErr e K < e k) → ∃ T, 0 < T ∧ T ≤ K ∧ ∀ (T' : ℕ), 0 < T' → Lex.Adjudication.termErr e T ≤ Lex.Adjudication.termErr e T'

def E06_101_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (e : ℕ → ℝ) (l l' : C.Law) (R : Lex.Courts.Reform C l l') (case : W.Being → ℝ) (K : ℕ), 0 < K → (∀ (k : ℕ), K ≤ k → Lex.Adjudication.termErr e K < e k) → ∀ (n : ℕ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.Adjudication.termErr e K * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.Adjudication.termErr e (K + n + 1) * case b) → 0 < R.stake case → ¬C.Superior l' l

def E06_101_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ) (E E' : ℝ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = E * case b ∧ Lex.Courts.mass C R.wrong' b = E' * case b) → E' ≤ E → (∀ b ∈ R.parties, 0 ≤ case b) → R.burden ≤ (E - E') * R.stake case → 0 < (E - E') * R.stake case → C.Superior l' l

def E06_101_c5 : Prop :=
  ∀ (e : ℕ → ℝ), StrictAnti e → ∀ (T : ℕ), 0 < T → Lex.Adjudication.termErr e (T + 1) < Lex.Adjudication.termErr e T

def E06_101 : Prop :=
  E06_101_c1 ∧ E06_101_c2 ∧ E06_101_c3 ∧ E06_101_c4 ∧ E06_101_c5

theorem E06_101_holds : E06_101 := by
  unfold E06_101
  exact ⟨(by unfold E06_101_c1; exact @Lex.Adjudication.longer_term_worse), (by unfold E06_101_c2; exact @Lex.Adjudication.exists_best_term), (by unfold E06_101_c3; exact @Lex.Adjudication.longer_not_superior), (by unfold E06_101_c4; exact @Lex.Courts.Reform.superior_rates_le), (by unfold E06_101_c5; exact @Lex.Adjudication.learning_longer_better)⟩

def E06_102_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ β : ℝ), 0 ≤ β → e₀ ≤ 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧ Lex.Courts.mass C R.wrong' b = e₀ * case b) → R.burden < β * (1 - e₀) * R.stake case → C.Superior l' l

def E06_102_c2 : Prop :=
  ∀ (b w ρ q₀ qL qH : ℝ), qL ≤ q₀ → q₀ < qH → b * (qH - qL) < ρ * w → Lex.EducationII.payNo b w ρ q₀ qH < Lex.EducationII.payNo b w ρ q₀ qL

def E06_102_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (j : W.Being), W.actor j → C.selfish s j → ∀ (hireH hireL : C.Action) (b qL qH : ℝ), C.payoffIf l s j hireH = Lex.EducationII.payTen b qH → C.payoffIf l s j hireL = Lex.EducationII.payTen b qL → 0 < b → qL < qH → C.act l s j ≠ hireL

def E06_102_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (j : W.Being), W.actor j → C.selfish s j → ∀ (hireH hireL : C.Action) (b w ρ q₀ qL qH : ℝ), C.payoffIf l s j hireH = Lex.EducationII.payNo b w ρ q₀ qH → C.payoffIf l s j hireL = Lex.EducationII.payNo b w ρ q₀ qL → qL ≤ q₀ → q₀ < qH → b * (qH - qL) < ρ * w → C.act l s j ≠ hireH

def E06_102 : Prop :=
  E06_102_c1 ∧ E06_102_c2 ∧ E06_102_c3 ∧ E06_102_c4

theorem E06_102_holds : E06_102 := by
  unfold E06_102
  exact ⟨(by unfold E06_102_c1; exact @Lex.Adjudication.nonrenewable_superior), (by unfold E06_102_c2; exact @Lex.EducationII.carmichael_noTenure), (by unfold E06_102_c3; exact @Lex.EducationII.tenured_hires_better), (by unfold E06_102_c4; exact @Lex.EducationII.incumbent_blocks)⟩

def E06_103_c1 : Prop :=
  ∀ (A₁ A₂ B : ℝ), 0 < A₁ → 0 < B → A₁ < A₂ → ∀ (t : ℝ), ∃ π, Lex.EducationII.ruleLoss A₁ B (Lex.EducationII.discThr A₁ B) π < Lex.EducationII.ruleLoss A₁ B t π ∨ Lex.EducationII.ruleLoss A₂ B (Lex.EducationII.discThr A₂ B) π < Lex.EducationII.ruleLoss A₂ B t π

def E06_103_c2 : Prop :=
  ∀ (A A' B : ℝ), 0 < A → 0 < B → A < A' → Lex.EducationII.discThr A B < Lex.EducationII.discThr A' B

def E06_103_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E₁ E₂ : Type) (inst : DecidableEq E₁) (inst_1 : DecidableEq E₂) (T₁ : Lex.Evidence.CivilTrial C E₁) (T₂ : Lex.Evidence.CivilTrial C E₂), C.chance T₁.defendant = C.chance T₂.defendant → C.chance T₁.claimant = C.chance T₂.claimant → T₁.lossC = T₂.lossC → T₁.lossD < T₂.lossD → T₁.tOf id < T₂.tOf id

def E06_103_c4 : Prop :=
  ∀ (A B : ℝ), 0 < A → 0 < B → ∀ (t π : ℝ), Lex.EducationII.ruleLoss A B (Lex.EducationII.discThr A B) π ≤ Lex.EducationII.ruleLoss A B t π

def E06_103_c5 : Prop :=
  ∀ (A B π : ℝ), 0 < A → 0 < B → (Lex.EducationII.findLoss A π < Lex.EducationII.clearLoss B π ↔ Lex.EducationII.discThr A B < π)

def E06_103_c6 : Prop :=
  ∀ (K cr er cs es H n : ℝ), 0 < cs + es * H - (cr + er * H) → (Lex.Regulation.ruleCost K cr er H n < Lex.Regulation.standardCost cs es H n ↔ K / (cs + es * H - (cr + er * H)) < n)

def E06_103 : Prop :=
  E06_103_c1 ∧ E06_103_c2 ∧ E06_103_c3 ∧ E06_103_c4 ∧ E06_103_c5 ∧ E06_103_c6

theorem E06_103_holds : E06_103 := by
  unfold E06_103
  exact ⟨(by unfold E06_103_c1; exact @Lex.EducationII.single_standard_worse), (by unfold E06_103_c2; exact @Lex.EducationII.discThr_strictMono), (by unfold E06_103_c3; exact @Lex.EducationII.graded_tOf), (by unfold E06_103_c4; exact @Lex.EducationII.thr_rule_best), (by unfold E06_103_c5; exact @Lex.EducationII.find_better_iff), (by unfold E06_103_c6; exact @Lex.Regulation.rule_better_iff)⟩

def E06_104_c1 : Prop :=
  ∀ (e δ θ L k k' : ℝ), Lex.EducationII.qLoss e (θ * δ) L k' < Lex.EducationII.qLoss e δ L k ↔ (1 - θ) * δ * L < k - k'

def E06_104_c2 : Prop :=
  ∀ (e₀ e₁ L h : ℝ), Lex.Courts.mathewsLoss e₁ L h < Lex.Courts.mathewsLoss e₀ L 0 ↔ h < (e₀ - e₁) * L

def E06_104 : Prop :=
  E06_104_c1 ∧ E06_104_c2

theorem E06_104_holds : E06_104 := by
  unfold E06_104
  exact ⟨(by unfold E06_104_c1; exact @Lex.EducationII.indirect_better_iff), (by unfold E06_104_c2; exact @Lex.Courts.mathews_iff)⟩

def E06_105_c1 : Prop :=
  ∀ (p β e : ℝ), p < 1 → 0 < β → e < 1 → Lex.Courts.finalErr p e < Lex.Courts.finalErr (p + (1 - p) * β) e

def E06_105_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (p β e : ℝ), p < 1 → 0 < β → e < 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.Courts.finalErr (p + (1 - p) * β) e * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.Courts.finalErr p e * case b) → R.burden < (Lex.Courts.finalErr (p + (1 - p) * β) e - Lex.Courts.finalErr p e) * R.stake case → C.Superior l' l

def E06_105_c3 : Prop :=
  ∀ (e₀ e₁ L h : ℝ), Lex.Courts.mathewsLoss e₁ L h < Lex.Courts.mathewsLoss e₀ L 0 ↔ h < (e₀ - e₁) * L

def E06_105_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ e₁ : ℝ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = e₀ * case b ∧ Lex.Courts.mass C R.wrong' b = e₁ * case b) → e₁ ≤ e₀ → R.burden < (e₀ - e₁) * R.stake case → C.Superior l' l

def E06_105 : Prop :=
  E06_105_c1 ∧ E06_105_c2 ∧ E06_105_c3 ∧ E06_105_c4

theorem E06_105_holds : E06_105 := by
  unfold E06_105
  exact ⟨(by unfold E06_105_c1; exact @Lex.Regulation.separation_lowers_error), (by unfold E06_105_c2; exact @Lex.Regulation.separation_superior), (by unfold E06_105_c3; exact @Lex.Courts.mathews_iff), (by unfold E06_105_c4; exact @Lex.Regulation.hearing_superior)⟩

def E06_106_c1 : Prop :=
  ∀ (α v c c₀ : ℝ), c₀ < c - α * v → ∀ (m : ℝ), m < c - α * v ∨ c₀ < m

def E06_106_c2 : Prop :=
  ∀ (α v c : ℝ), α * v < c → c < v → α * v - c < 0 ∧ 0 < v - c

def E06_106_c3 : Prop :=
  ∀ (m : ℝ), m < 5 - 1 * 1 ∨ 2 < m

def E06_106_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (α : Type) [Nonempty C.State] (G : Finset W.Being) (lT lB : C.Law)
    (a q : ℝ) (τ : W.Being → α) (ρ : α → ℝ),
    (∀ (s : C.State), ∀ b ∈ G, C.welfare lT s b = a - ρ (τ b)) →
      (∀ (s : C.State), ∀ b ∈ G, C.welfare lB s b = a - q) →
        ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (τ b) →
          (∀ (s : C.State), ∀ b ∉ G, C.welfare lT s b = C.welfare lB s b) →
            ∀ b₀ ∈ G, q < ρ (τ b₀) → lB ∈ C.feasible → C.Superior lB lT ∧ ¬C.Justified lT

def E06_106 : Prop :=
  E06_106_c1 ∧ E06_106_c2 ∧ E06_106_c3 ∧ E06_106_c4

theorem E06_106_holds : E06_106 := by
  unfold E06_106
  exact ⟨(by unfold E06_106_c1; exact @Lex.EducationII.school_led_fails), (by unfold E06_106_c2; exact @Lex.EducationII.school_bears_cost), (by unfold E06_106_c3; exact @Lex.EducationII.Models.school_example), (by unfold E06_106_c4; exact @Lex.EqualityII.ownCost_not_justified)⟩

def E06_107_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lF lMC : C.Law) (x u L lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lMC ∈ C.feasible → C.Surplus G k0 lF (x - L) → C.Surplus G k0 lMC (x - u) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lF s b ≤ C.welfare lMC s b) → (∀ (s : C.State), C.lossOf G lF lMC s ≤ M) → Max.max (lam - 1) 0 * M < L - u → ¬C.Justified lF

def E06_107_c2 : Prop :=
  ∀ (e₀ e₁ vOn vOut h : ℝ), Lex.Courts.mathewsLoss e₁ (Lex.Intermediaries.removalLoss vOn vOut) h < Lex.Courts.mathewsLoss e₀ (Lex.Intermediaries.removalLoss vOn vOut) 0 ↔ h < (e₀ - e₁) * Lex.Intermediaries.removalLoss vOn vOut

def E06_107_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ e₁ : ℝ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = e₀ * case b ∧ Lex.Courts.mass C R.wrong' b = e₁ * case b) → e₁ ≤ e₀ → R.burden < (e₀ - e₁) * R.stake case → C.Superior l' l

def E06_107_c4 : Prop :=
  ∀ (p ε r : ℝ), 0 < p → p < 1 → 0 < r → ε < 1 → Lex.Regulation.indepRate p ε r < Lex.Regulation.sameRate p ε r

def E06_107 : Prop :=
  E06_107_c1 ∧ E06_107_c2 ∧ E06_107_c3 ∧ E06_107_c4

theorem E06_107_holds : E06_107 := by
  unfold E06_107
  exact ⟨(by unfold E06_107_c1; exact @Lex.Migrate.IntermediariesW.moderation_not_justified_W), (by unfold E06_107_c2; exact @Lex.Intermediaries.appeal_owed_iff), (by unfold E06_107_c3; exact @Lex.Intermediaries.appeal_superior), (by unfold E06_107_c4; exact @Lex.Intermediaries.independent_appeal_better)⟩

def E06_108_c1 : Prop :=
  ∀ (L s u : ℝ), L ≤ s → s < u → L < u

def E06_108_c2 : Prop :=
  ∀ (sI s k u : ℝ), sI ≤ s → s + k < u → sI + k < u

def E06_108_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lMC lF : C.Law) (x u L lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lF ∈ C.feasible → C.Surplus G k0 lMC (x - u) → C.Surplus G k0 lF (x - L) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lMC s b ≤ C.welfare lF s b) → (∀ (s : C.State), C.lossOf G lMC lF s ≤ M) → Max.max (lam - 1) 0 * M < u - L → ¬C.Justified lMC

def E06_108 : Prop :=
  E06_108_c1 ∧ E06_108_c2 ∧ E06_108_c3

theorem E06_108_holds : E06_108 := by
  unfold E06_108
  exact ⟨(by unfold E06_108_c1; exact @Lex.Intermediaries.mustcarry_rejected_of_competition), (by unfold E06_108_c2; exact @Lex.Intermediaries.interop_beats_mustcarry), (by unfold E06_108_c3; exact @Lex.Migrate.IntermediariesW.mustcarry_not_justified_W)⟩

def E06_109_c1 : Prop :=
  ∀ (c₁ c₂ : ℝ), Lex.Intermediaries.fifoCost c₁ c₂ - Lex.Intermediaries.prioCost c₁ c₂ = (c₁ - c₂) / 2

def E06_109_c2 : Prop :=
  ∀ (c₁ c₂ : ℝ), c₂ < c₁ → Lex.Intermediaries.prioCost c₁ c₂ < Lex.Intermediaries.fifoCost c₁ c₂

def E06_109_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lBan lP : C.Law) (x n c₁ c₂ e lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lP ∈ C.feasible → C.Surplus G k0 lBan (x - n * Lex.Intermediaries.fifoCost c₁ c₂) → C.Surplus G k0 lP (x - (n * Lex.Intermediaries.prioCost c₁ c₂ + e)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lBan s b ≤ C.welfare lP s b) → (∀ (s : C.State), C.lossOf G lBan lP s ≤ M) → Max.max (lam - 1) 0 * M < n * ((c₁ - c₂) / 2) - e → ¬C.Justified lBan

def E06_109_c4 : Prop :=
  ∀ (c d₀ d₁ dF : ℝ), 0 ≤ c → d₀ ≤ dF → Lex.Intermediaries.prioPrice c d₀ d₁ ≤ Lex.Intermediaries.prioPrice c dF d₁

def E06_109_c5 : Prop :=
  ¬(Lex.Worlds.Gen3.allocC fun x => 0).Justified Lex.Intermediaries.Models.lBan ∧ Lex.BadMinority (Lex.Worlds.Gen3.allocC fun x => 0)

def E06_109 : Prop :=
  E06_109_c1 ∧ E06_109_c2 ∧ E06_109_c3 ∧ E06_109_c4 ∧ E06_109_c5

theorem E06_109_holds : E06_109 := by
  unfold E06_109
  exact ⟨(by unfold E06_109_c1; exact @Lex.Intermediaries.priority_saves), (by unfold E06_109_c2; exact @Lex.Intermediaries.priority_strict), (by unfold E06_109_c3; exact @Lex.Migrate.IntermediariesW.priority_ban_not_justified_W), (by unfold E06_109_c4; exact @Lex.Intermediaries.floor_caps_price), (by unfold E06_109_c5; exact @Lex.Intermediaries.Models.priority_model)⟩

def E06_110_c1 : Prop :=
  ∀ (M m Δ s : ℝ), Δ ≤ s → 0 < m → Lex.Intermediaries.ispPay Bool.false M m Δ s < Lex.Intermediaries.ispPay Bool.true M m Δ s

def E06_110_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lB lN : C.Law) (x Δ e lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lN ∈ C.feasible → C.Surplus G k0 lB (x - Δ) → C.Surplus G k0 lN (x - e) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lB s b ≤ C.welfare lN s b) → (∀ (s : C.State), C.lossOf G lB lN s ≤ M) → Max.max (lam - 1) 0 * M < Δ - e → ¬C.Justified lB

def E06_110_c3 : Prop :=
  ∀ (c' d₀ d₀' : ℝ), 0 < c' → d₀ < d₀' → c' * d₀ < c' * d₀'

def E06_110 : Prop :=
  E06_110_c1 ∧ E06_110_c2 ∧ E06_110_c3

theorem E06_110_holds : E06_110 := by
  unfold E06_110
  exact ⟨(by unfold E06_110_c1; exact @Lex.Intermediaries.block_pays_of_lockin), (by unfold E06_110_c2; exact @Lex.Migrate.IntermediariesW.blocking_not_justified_W), (by unfold E06_110_c3; exact @Lex.Intermediaries.degrade_harms)⟩

def E06_111_c1 : Prop :=
  ∀ (ι : Type) (s : Finset ι) (hs : s.Nonempty) (v : ι → ℝ), (∃ i ∈ s, v i < s.sup' hs v) → HDiv.hDiv (α := ℝ) (∑ i ∈ s, v i) ↑s.card < s.sup' hs v

def E06_111_c2 : Prop :=
  ∀ (vmax vw t : ℝ), vw < vmax → 0 < t → 0 < Lex.Intermediaries.resaleLoss vmax vw t

def E06_111_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lL lA : C.Law) (x mean vmax e lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lA ∈ C.feasible → C.Surplus G k0 lL (x + mean) → C.Surplus G k0 lA (x + (vmax - e)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lL s b ≤ C.welfare lA s b) → (∀ (s : C.State), C.lossOf G lL lA s ≤ M) → Max.max (lam - 1) 0 * M < vmax - e - mean → ¬C.Justified lL

def E06_111_c4 : Prop :=
  ∀ (v b m : ℝ), Lex.Space.vickrey v b m ≤ Lex.Space.vickrey v v m

def E06_111_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ)
    (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ),
    Lex.Space.Race C G lr base V c win t e →
      ∀ la ∈ C.feasible,
        (∀ (s : C.State), ∀ b ∈ G, base b < C.welfare la s b) →
          (∀ (s : C.State), ∀ b ∉ G, C.welfare lr s b ≤ C.welfare la s b) → ¬C.Justified lr

def E06_111 : Prop :=
  E06_111_c1 ∧ E06_111_c2 ∧ E06_111_c3 ∧ E06_111_c4 ∧ E06_111_c5

theorem E06_111_holds : E06_111 := by
  unfold E06_111
  exact ⟨(by unfold E06_111_c1; exact @Lex.Intermediaries.lottery_lt_max), (by unfold E06_111_c2; exact @Lex.Intermediaries.resale_loss_pos), (by unfold E06_111_c3; exact @Lex.Migrate.IntermediariesW.lottery_not_justified_W), (by unfold E06_111_c4; exact @Lex.Space.vickrey_truthful), (by unfold E06_111_c5; exact @Lex.Space.Race.not_justified)⟩

def E06_113_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lM lF : C.Law) (u : W.Being), lF ∈ C.feasible → (∀ (s : C.State) (b : W.Being), C.welfare lM s b ≤ C.welfare lF s b) → (∃ s, C.welfare lM s u < C.welfare lF s u) → ¬C.Justified lM

def E06_113_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lM lF : C.Law) (u : W.Being), lF ∈ C.feasible → (∀ (s : C.State) (b : W.Being), C.welfare lM s b ≤ C.welfare lF s b) → (∃ s, C.welfare lM s u < C.welfare lF s u) → ¬C.Justified lM

def E06_113_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lam L : ℝ) (_inst : Nonempty C.State) (lv lc : C.Law) (v : ℝ → ℝ) (n GN GS κ : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lc ∈ C.feasible → (∀ (s : C.State), C.total G lv s = n * v GN - GN + κ) → (∀ (s : C.State), C.total G lc s = n * v GS - GS + κ) → (∀ (s : C.State), ∀ c ∉ G, C.welfare lv s c ≤ C.welfare lc s c) → (∀ (s : C.State), C.lossOf G lv lc s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (n * v GS - GS - (n * v GN - GN)) → ¬C.Justified lv

def E06_113_c4 : Prop :=
  ∀ (v : ℝ → ℝ) (n GN GS g : ℝ), 1 < n → StrictMono v → ConcaveOn ℝ Set.univ v → 0 < g → (∀ (x : ℝ), GN - g ≤ x → v x - x ≤ v GN - GN) → 0 ≤ GN → (∀ (x : ℝ), 0 ≤ x → n * v x - x ≤ n * v GS - GS) → GN ≤ GS

def E06_113_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lv lc : C.Law) (v : ℝ → ℝ) (n GN GS g κ : ℝ) (_inst : Nonempty C.State), C.BoundedTransfers G → lc ∈ C.feasible → (∀ (s : C.State), C.total G lv s = n * v GN - GN + κ) → (∀ (s : C.State), C.total G lc s = n * v GS - GS + κ) → (∀ (s : C.State), ∀ c ∉ G, C.welfare lv s c ≤ C.welfare lc s c) → 1 < n → StrictMono v → ConcaveOn ℝ Set.univ v → 0 < g → (∀ (x : ℝ), GN - g ≤ x → v x - x ≤ v GN - GN) → 0 < GN → (∀ (x : ℝ), 0 ≤ x → n * v x - x ≤ n * v GS - GS) → DifferentiableAt ℝ v GN → ¬C.Justified lv

def E06_113 : Prop :=
  E06_113_c1 ∧ E06_113_c2 ∧ E06_113_c3 ∧ E06_113_c4 ∧ E06_113_c5

theorem E06_113_holds : E06_113 := by
  unfold E06_113
  exact ⟨(by unfold E06_113_c1; exact @Lex.Associations.closedShop_not_justified), (by unfold E06_113_c2; exact @Lex.Employment.membership_not_justified), (by unfold E06_113_c3; exact @Lex.Migrate.MarketFailuresTUW.voluntary_not_justified_W), (by unfold E06_113_c4; exact @Lex.MarketFailures.publicGood_underprovision), (by unfold E06_113_c5; exact @Lex.DisclosureBoundedTransfers.voluntary_not_justified_bounded)⟩

def E06_114_c1 : Prop :=
  ∀ (V : Type) [inst : Fintype V] [inst_1 : DecidableEq V] (w : V → ℝ) (E : Finset V),
    (∀ v ∉ E, w v = 0) →
      ∀ (μ : Finset V → ℝ),
        (∀ (S : Finset V), 0 ≤ μ S) →
          ∀ (φ : ℝ → ℝ),
            Monotone φ →
              ∀ (f : Lex.Majority.Decision V),
                Lex.Majority.veilValue w μ φ f ≤ Lex.Majority.veilValue w μ φ (Lex.Majority.majorityOn w E)

def E06_114_c2 : Prop :=
  ∀ (V : Type) [inst : Fintype V] [inst_1 : DecidableEq V] (w : V → ℝ) (E : Finset V),
    (∀ v ∉ E, w v = 0) →
      ∀ (μ : Finset V → ℝ),
        (∀ (S : Finset V), 0 ≤ μ S) →
          ∀ (φ : ℝ → ℝ),
            Monotone φ →
              ∀ (f : Lex.Majority.Decision V),
                Lex.Majority.veilValue w μ φ f ≤ Lex.Majority.veilValue w μ φ (Lex.Majority.majorityOn w E)

def E06_114_c3 : Prop :=
  ∀ (a b p w Lw : ℝ), 0 < b → w ≤ p → a + p ≤ 2 * w → b * Lw = w - a → ∀ (L : ℝ), 0 ≤ L → (p - Max.max (a + b * L) w) * L ≤ (p - Max.max (a + b * Lw) w) * Lw

def E06_114_c4 : Prop :=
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

def E06_114 : Prop :=
  E06_114_c1 ∧ E06_114_c2 ∧ E06_114_c3 ∧ E06_114_c4

theorem E06_114_holds : E06_114 := by
  unfold E06_114
  exact ⟨(by unfold E06_114_c1; exact @Lex.Associations.votes_by_stake_best), (by unfold E06_114_c2; exact @Lex.Elections.stake_majority_best), (by unfold E06_114_c3; exact @Lex.Employment.union_bilateral), (by unfold E06_114_c4; exact @Lex.Migrate.EmploymentW.unionBan_not_justified_reach)⟩

def E06_116_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (k0 : C.State → ℝ) (lam M : ℝ) (_inst : Nonempty C.State) (lS lD : C.Law) (X : Type) (ι : Type) (E : Finset ι) (cs π : ι → X → ℝ) (H x0 : ℝ) (xbar : X) (xo : ι → X), C.CostlyTransfers G lam → 1 ≤ lam → lD ∈ C.feasible → C.Surplus G k0 lS (x0 - ∑ i ∈ E, (cs i xbar + π i xbar * H)) → C.Surplus G k0 lD (x0 - ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b ≤ C.welfare lD s b) → (∀ (s : C.State), C.lossOf G lS lD s ≤ M) → (lam - 1) * M < HSub.hSub (α := ℝ) (∑ i ∈ E, (cs i xbar + π i xbar * H)) (∑ i ∈ E, (cs i (xo i) + π i (xo i) * H)) → ¬C.Justified lS

def E06_116_c2 : Prop :=
  ∀ (X : Type) (κ π : X → ℝ) (H : ℝ) (x : X), (∀ (y : X), Lex.Employment.safetyCost κ (fun z => π z * H) x ≤ Lex.Employment.safetyCost κ (fun z => π z * H) y) → ∀ (y : X), κ x + π x * H ≤ κ y + π y * H

def E06_116_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (k0 : C.State → ℝ) (lam M : ℝ) (_inst : Nonempty C.State) (lN lD : C.Law) (X : Type) (cs π : X → ℝ) (H x0 : ℝ) (x xs : X), C.CostlyTransfers G lam → 1 ≤ lam → lD ∈ C.feasible → C.Surplus G k0 lN (x0 - (cs x + π x * H)) → C.Surplus G k0 lD (x0 - (cs xs + π xs * H)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lD s b) → (∀ (s : C.State), C.lossOf G lN lD s ≤ M) → (lam - 1) * M < cs x + π x * H - (cs xs + π xs * H) → ¬C.Justified lN

def E06_116_c4 : Prop :=
  ∀ (lam sG bG bB sB : ℝ), 0 < lam → sG < bG → (1 - lam) * (bB - sB) < lam * (bG - sG) + (1 - lam) * (bB - sB)

def E06_116 : Prop :=
  E06_116_c1 ∧ E06_116_c2 ∧ E06_116_c3 ∧ E06_116_c4

theorem E06_116_holds : E06_116 := by
  unfold E06_116
  exact ⟨(by unfold E06_116_c1; exact @Lex.Migrate.EmploymentW.standard_not_justified_reach), (by unfold E06_116_c2; exact @Lex.Employment.rosen), (by unfold E06_116_c3; exact @Lex.Migrate.EmploymentW.nondisclosure_not_justified_reach), (by unfold E06_116_c4; exact @Lex.MarketFailures.disclosure_gain)⟩

def E06_117_c1 : Prop :=
  ∀ (w : Lex.IP.Work), 0 < w.prof → 0 < w.dwl → w.cost ≤ w.own → w.cost < w.val + w.own → ∀ (x : ℝ), 0 < x → w.surplus x < w.surplus 0

def E06_117_c2 : Prop :=
  ∀ (w : Lex.IP.Work), 0 < w.prof → 0 < w.dwl → w.cost ≤ w.own → w.cost < w.val + w.own → ∀ (x : ℝ), 0 < x → w.surplus x < w.surplus 0

def E06_117_c3 : Prop :=
  ∀ (w : Lex.IP.Work) (ex q : ℝ), 0 < w.prof → q < 1 → w.own < w.cost → (w.surplus w.least < w.prizeSurplus ex q (w.leastPrize q) ↔ ex * w.prof < w.dwl * (1 - q))

def E06_117 : Prop :=
  E06_117_c1 ∧ E06_117_c2 ∧ E06_117_c3

theorem E06_117_holds : E06_117 := by
  unfold E06_117
  exact ⟨(by unfold E06_117_c1; exact @Lex.IPII.results_free), (by unfold E06_117_c2; exact @Lex.IP.Work.anyway_no_right), (by unfold E06_117_c3; exact @Lex.IPII.prize_for_goal_iff)⟩

def E06_118_c1 : Prop :=
  ∀ (ρ q : ℝ), 0 < ρ → ρ < 1 / 2 → ρ ≤ q → Lex.Majority.panelErr ρ < q

def E06_118_c2 : Prop :=
  ∀ (ρ : ℝ), 0 < ρ → ρ < 1 / 2 → Lex.Majority.panelErr ρ < ρ

def E06_118_c3 : Prop :=
  ∀ (ρ : ℝ), Lex.Majority.panelErr ρ = 3 * ρ ^ 2 - 2 * ρ ^ 3

def E06_118_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W), Lex.BadMinority C → ∀ (j : W.Being), W.actor j → 0 < C.pBad j / ∑ s ∈ C.states, C.prob s → Lex.Majority.panelErr (C.pBad j / ∑ s ∈ C.states, C.prob s) < C.pBad j / ∑ s ∈ C.states, C.prob s

def E06_118 : Prop :=
  E06_118_c1 ∧ E06_118_c2 ∧ E06_118_c3 ∧ E06_118_c4

theorem E06_118_holds : E06_118 := by
  unfold E06_118
  exact ⟨(by unfold E06_118_c1; exact @Lex.IPII.lot_beats_appointed), (by unfold E06_118_c2; exact @Lex.Majority.lot_panel_lt), (by unfold E06_118_c3; exact @Lex.Majority.panelErr_eq), (by unfold E06_118_c4; exact @Lex.IPII.lot_panel_of_badMinority)⟩

def E06_119_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lam L : ℝ) (_inst : Nonempty C.State) (lm lr : C.Law) (U K : ℝ → ℝ) (qM qE κ : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lr ∈ C.feasible → (∀ (s : C.State), C.total G lm s = U qM - K qM + κ) → (∀ (s : C.State), C.total G lr s = U qE - K qE + κ) → (∀ (s : C.State), ∀ c ∉ G, C.welfare lm s c ≤ C.welfare lr s c) → (∀ (s : C.State), C.lossOf G lm lr s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (U qE - K qE - (U qM - K qM)) → ¬C.Justified lm

def E06_119_c2 : Prop :=
  ∀ (U P K : ℝ → ℝ) (qM qE : ℝ), HasDerivAt U (P qM) qM → DifferentiableAt ℝ P qM → DifferentiableAt ℝ K qM → deriv P qM < 0 → 0 < qM → (∀ (q : ℝ), 0 ≤ q → q * P q - K q ≤ qM * P qM - K qM) → (∀ (q : ℝ), 0 ≤ q → U q - K q ≤ U qE - K qE) → U qM - K qM < U qE - K qE

def E06_119_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → ∀ (l l' : C.Law) (S S' : ℝ), l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - S = C.total G l' s - S') → (∀ (s : C.State), C.lossOf G l l' s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (S' - S) → ¬C.Justified l

def E06_119_c4 : Prop :=
  ∀ (a b p w qw qC : ℝ), 0 < b → b * qw = w - a → b * qC = p - a → w < p → Lex.StatusLifts.surplus a b p qw < Lex.StatusLifts.surplus a b p qC

def E06_119_c5 : Prop :=
  ∀ (a b p w qw qM : ℝ), 0 < b → b * qw = w - a → 2 * b * qM = p - a → a + p < 2 * w → w ≤ p → Lex.StatusLifts.surplus a b p qM < Lex.StatusLifts.surplus a b p qw

def E06_119_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being), C.BoundedTransfers G → ∀ (a b p w qw qC : ℝ), 0 < b → b * qw = w - a → b * qC = p - a → w < p → ∀ (κ₀ : C.State → ℝ) (lE lR : C.Law), (∀ (s : C.State), C.total G lE s = κ₀ s + Lex.StatusLifts.surplus a b p qw) → (∀ (s : C.State), C.total G lR s = κ₀ s + Lex.StatusLifts.surplus a b p qC) → (∀ (s : C.State), ∀ c ∉ G, C.welfare lE s c ≤ C.welfare lR s c) → lR ∈ C.feasible → ¬C.Justified lE

def E06_119_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being), C.BoundedTransfers G → ∀ (a b p w qw qM : ℝ), 0 < b → b * qw = w - a → 2 * b * qM = p - a → a + p < 2 * w → w ≤ p → ∀ (κ₀ : C.State → ℝ) (lM lE : C.Law), (∀ (s : C.State), C.total G lM s = κ₀ s + Lex.StatusLifts.surplus a b p qM) → (∀ (s : C.State), C.total G lE s = κ₀ s + Lex.StatusLifts.surplus a b p qw) → (∀ (s : C.State), ∀ c ∉ G, C.welfare lM s c ≤ C.welfare lE s c) → lE ∈ C.feasible → ¬C.Justified lM

def E06_119_c8 : Prop :=
  ∀ (a b p w Lw : ℝ), 0 < b → w ≤ p → a + p ≤ 2 * w → b * Lw = w - a → ∀ (L : ℝ), 0 ≤ L → (p - Max.max (a + b * L) w) * L ≤ (p - Max.max (a + b * Lw) w) * Lw

def E06_119 : Prop :=
  E06_119_c1 ∧ E06_119_c2 ∧ E06_119_c3 ∧ E06_119_c4 ∧ E06_119_c5 ∧ E06_119_c6 ∧ E06_119_c7 ∧ E06_119_c8

theorem E06_119_holds : E06_119 := by
  unfold E06_119
  exact ⟨(by unfold E06_119_c1; exact @Lex.Migrate.MarketFailuresTUW.monopoly_not_justified_W), (by unfold E06_119_c2; exact @Lex.MarketFailures.monopoly_inefficient), (by unfold E06_119_c3; exact @Lex.Migrate.MarketFailuresW.not_justified_of_deadweight_W), (by unfold E06_119_c4; exact @Lex.StatusLifts.exemption_short_of_efficient), (by unfold E06_119_c5; exact @Lex.StatusLifts.exemption_beats_monopsony), (by unfold E06_119_c6; exact @Lex.StatusLifts.exemption_rejected_bt), (by unfold E06_119_c7; exact @Lex.StatusLifts.monopsony_rejected_bt), (by unfold E06_119_c8; exact @Lex.Employment.union_bilateral)⟩

def E06_120_c1 : Prop :=
  ∀ (v₁ v₂ : ℝ), v₁ < v₂ → Lex.Space.vickrey v₂ v₂ v₁ = v₂ - v₁ ∧ Lex.Space.vickrey v₁ v₁ v₂ = 0

def E06_120_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (inst : DecidableEq W.Being) (P L : Finset W.Being), Disjoint P L → P.Nonempty → L.Nonempty → ∀ (lp lt : C.Law) (w0 x R : ℝ), 0 < R → (∀ b ∈ P ∪ L, C.chance b = w0) → (∀ (s : C.State), ∀ b ∈ P, C.welfare lp s b = x + R / ↑P.card) → (∀ (s : C.State), ∀ b ∈ L, C.welfare lp s b = x) → (∀ (s : C.State), ∀ b ∈ P ∪ L, C.welfare lt s b = x + R / ↑(P ∪ L).card) → (∀ (s : C.State), ∀ b ∉ P ∪ L, C.welfare lp s b = C.welfare lt s b) → C.Superior lt lp

def E06_120_c3 : Prop :=
  ∀ (v b m : ℝ), Lex.Space.vickrey v b m ≤ Lex.Space.vickrey v v m

def E06_120 : Prop :=
  E06_120_c1 ∧ E06_120_c2 ∧ E06_120_c3

theorem E06_120_holds : E06_120 := by
  unfold E06_120
  exact ⟨(by unfold E06_120_c1; exact @Lex.Resources.openAuction_nonuse), (by unfold E06_120_c2; exact @Lex.Resources.publicLandRent_in_trust), (by unfold E06_120_c3; exact @Lex.Space.vickrey_truthful)⟩

end Lex.Clauses.Qual.Annex
