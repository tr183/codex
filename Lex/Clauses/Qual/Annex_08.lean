import Lex.AIGovernance
import Lex.Axioms
import Lex.Bottlenecks
import Lex.BoundedTransfers
import Lex.Checks
import Lex.ChecksOrder
import Lex.Clauses.Qual.FeaturesAnnex
import Lex.ConflictOfLaws
import Lex.CounterIntl
import Lex.Courts
import Lex.CriminalProcedure
import Lex.CulturalProperty
import Lex.Cyberspace
import Lex.Defence
import Lex.Elections
import Lex.Employment
import Lex.ExportRenewal
import Lex.GlobalGoods
import Lex.Health
import Lex.HumanRights
import Lex.IPII
import Lex.Immigration
import Lex.Insolvency
import Lex.International
import Lex.Majority
import Lex.Markets
import Lex.Migrate.ContractsIIW
import Lex.Migrate.CulturalPropertyW
import Lex.Migrate.ExportRenewalW
import Lex.Migrate.HumanRightsW
import Lex.Migrate.IPIIW
import Lex.Migrate.ImmigrationW
import Lex.Migrate.PolitiesW
import Lex.Migrate.QuickWinsW
import Lex.Migrate.TradeIIW
import Lex.Migrate.TreatiesW
import Lex.NationalSecurity
import Lex.Peace
import Lex.PersonalRights
import Lex.Polities
import Lex.PublicDebt
import Lex.QuickWins
import Lex.Regulation
import Lex.Space
import Lex.Subsidiarity
import Lex.Torts
import Lex.TradeII
import Lex.Treaties
import Lex.WarLaw

set_option linter.unusedVariables false

universe u_1 u_2 u_3 u_4 u_5 u_6

namespace Lex.Clauses.Qual.Annex

def E08_1_c1 : Prop :=
  Lex.International.oneWeightMerged ![2, 2, 0] < Lex.International.oneWeightMerged ![0, 0, 3] ∧ Lex.International.oneWeightSplit ![0, 0, 3] < Lex.International.oneWeightSplit ![2, 2, 0]

def E08_1_c2 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → φ 0 + φ 0 + φ 3 ≤ φ 2 + φ 2 + φ 0

def E08_1_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) [inst : DecidableEq ι] (pol : W.Being → ι) (T : ℕ) (φ : ℝ → ℝ)
    (l : C.Law),
    C.value T φ l = ∑ p ∈ Finset.image pol (W.upto T), ∑ b ∈ W.upto T with pol b = p, C.chance b * C.expect φ l b

def E08_1_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law),
    l ∈ C.feasible →
      l' ∈ C.feasible →
        (∀ (s : C.State) (b : W.Being), C.welfare l' s b = C.welfare l s b) → (C.Justified l ↔ C.Justified l')

def E08_1 : Prop :=
  E08_1_c1 ∧ E08_1_c2 ∧ E08_1_c3 ∧ E08_1_c4

theorem E08_1_holds : E08_1 := by
  unfold E08_1
  exact ⟨(by unfold E08_1_c1; exact @Lex.International.oneWeight_depends_on_borders), (by unfold E08_1_c2; exact @Lex.International.veil_ignores_borders), (by unfold E08_1_c3; exact @Lex.International.value_by_polity), (by unfold E08_1_c4; exact @Lex.International.justified_iff_of_welfare)⟩

def E08_3_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law), l ∈ C.feasible → l' ∈ C.feasible → (∀ (s : C.State) (b : W.Being), C.welfare l' s b = C.welfare l s b) → (C.Justified l ↔ C.Justified l')

def E08_3_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (j : C.Level) (t : C.Task) (b : W.Being), b ∈ C.affected t → b ∉ C.scope j → ¬C.able j t

def E08_3_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law),
    l ∈ C.feasible →
      l' ∈ C.feasible →
        (∀ (s : C.State) (b : W.Being), C.welfare l' s b = C.welfare l s b) → (C.Justified l ↔ C.Justified l')

def E08_3_c4 : Prop :=
  ∀ (L : Type) (feas : Set L) (w : L → Fin 4 → Fin 4 → ℝ) (fr : L → Fin 4 → Unit → Prop), ¬(Lex.Polities.Models.mk L feas w fr).able 0 0 ∧ (Lex.Polities.Models.mk L feas w fr).able 2 0 ∧ (Lex.Polities.Models.mk L feas w fr).able 3 1 ∧ (Lex.Polities.Models.mk L feas w fr).able 4 2 ∧ (Lex.Polities.Models.mk L feas w fr).smaller 4 1

def E08_3 : Prop :=
  E08_3_c1 ∧ E08_3_c2 ∧ E08_3_c3 ∧ E08_3_c4

theorem E08_3_holds : E08_3 := by
  unfold E08_3
  exact ⟨(by unfold E08_3_c1; exact @Lex.Polities.recognition_no_weight), (by unfold E08_3_c2; exact @Lex.Polities.not_able_of_unreached), (by unfold E08_3_c3; exact @Lex.International.justified_iff_of_welfare), (by unfold E08_3_c4; exact @Lex.Polities.Models.levels_model)⟩

open scoped Classical in

def E08_4_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (S R : Finset W.Being) (lam : ℝ),
    S.Nonempty →
      C.CostlyTransfers (S ∪ R) lam →
        0 ≤ lam →
          ∀ (lU lX : C.Law),
            lU ∈ C.feasible →
              (∀ b ∈ S, C.expWelfare lU b < C.expWelfare lX b) →
                (∀ (s : C.State), ∀ b ∉ S ∪ R, C.welfare lX s b ≤ C.welfare lU s b) →
                  (∀ (s : C.State),
                      Max.max (lam - 1) 0 * C.lossOf (S ∪ R) lX lU s <
                        C.total (S ∪ R) lU s - C.total (S ∪ R) lX s) →
                    0 < C.margin S lX lU ∧ ¬C.Justified lX

def E08_4_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lam : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → ∀ (l l' : C.Law), l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), Max.max (lam - 1) 0 * C.lossOf G l l' s ≤ C.total G l' s - C.total G l s) → (∃ s, Max.max (lam - 1) 0 * C.lossOf G l l' s < C.total G l' s - C.total G l s) → ¬C.Justified l

def E08_4_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (V : Lex.Levels C) (t : C.Task) (j : C.Level) (b : W.Being), b ∈ C.affected t → b ∉ C.scope j → ¬C.Decides V t j

def E08_4_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law), C.Justified l → Lex.Subsidiarity.Unable C → ∀ (t : C.Task) (S R : Set W.Being), S ⊆ C.affected t → R ⊆ C.affected t → S ∪ R ⊆ C.scope (C.assigned l t)

def E08_4_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (V : Lex.Levels C) (t : C.Task) (j : C.Level), C.Decides V t j → ∀ (E : Finset W.Being) (b : W.Being), b ∈ E → b ∈ C.affected t → W.party b → b ∈ C.electorate t j E

def E08_4_c6 : Prop :=
  (Lex.Polities.Models.mkT (Lex.Polities.Models.baseS 1)).Transfers Finset.univ ∧ (Lex.Polities.Models.mkT (Lex.Polities.Models.baseS 1)).Justified (Bool.false, 0) ∧ 0 < (Lex.Polities.Models.mkT (Lex.Polities.Models.baseS 1)).margin {0} (Bool.true, 0) (Bool.false, 0) ∧ ¬(Lex.Polities.Models.mkT (Lex.Polities.Models.baseS 1)).Justified (Bool.true, 0) ∧ Lex.BadMinority (Lex.Polities.Models.mkT (Lex.Polities.Models.baseS 1))

def E08_4_c7 : Prop :=
  (Lex.Polities.Models.mk Bool Set.univ Lex.Polities.Models.wN fun x x_1 x_2 => True).Justified Bool.false ∧ (Lex.Polities.Models.mk Bool Set.univ Lex.Polities.Models.wN fun x x_1 x_2 => True).Justified Bool.true

def E08_4_fix : Prop :=
  E08_4_c1 ∧ E08_4_c2 ∧ E08_4_c3 ∧ E08_4_c4 ∧ E08_4_c5 ∧ E08_4_c6 ∧ E08_4_c7

theorem E08_4_fix_holds : E08_4_fix := by
  unfold E08_4_fix
  exact ⟨(by unfold E08_4_c1; exact @Lex.Migrate.PolitiesW.secession_by_part_rejected_W), (by unfold E08_4_c2; exact @Lex.Migrate.PolitiesW.border_change_rejected_W), (by unfold E08_4_c3; exact @Lex.Polities.part_level_cannot_decide), (by unfold E08_4_c4; exact @Lex.Polities.Justified.secession_level), (by unfold E08_4_c5; exact @Lex.Polities.remainder_votes), (by unfold E08_4_c6; exact @Lex.Polities.Models.s1_results), (by unfold E08_4_c7; exact @Lex.Polities.Models.n_both_justified)⟩

def E08_4 : Prop :=
  E08_4_fix ∧ NotDerived "the welfare rejection holds only below λ* = the remainder's total loss over the part's total gain"

def E08_4_gap : Prop := NotDerived "the welfare rejection holds only below λ* = the remainder's total loss over the part's total gain"

open scoped Classical in

def E08_5_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (S R : Finset W.Being) (lam : ℝ),
    R.Nonempty →
      C.CostlyTransfers (S ∪ R) lam →
        0 ≤ lam →
          ∀ (lU lX : C.Law),
            lX ∈ C.feasible →
              (∀ b ∈ R, C.expWelfare lX b < C.expWelfare lU b) →
                (∀ (s : C.State), ∀ b ∉ S ∪ R, C.welfare lU s b ≤ C.welfare lX s b) →
                  (∀ (s : C.State),
                      Max.max (lam - 1) 0 * C.lossOf (S ∪ R) lU lX s <
                        C.total (S ∪ R) lX s - C.total (S ∪ R) lU s) →
                    0 < C.margin R lU lX ∧ ¬C.Justified lU

def E08_5_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lam : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → ∀ (l l' : C.Law), l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), Max.max (lam - 1) 0 * C.lossOf G l l' s ≤ C.total G l' s - C.total G l s) → (∃ s, Max.max (lam - 1) 0 * C.lossOf G l l' s < C.total G l' s - C.total G l s) → ¬C.Justified l

def E08_5_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (V : Lex.Levels C) (t : C.Task) (j : C.Level), C.Decides V t j → ∀ (E : Finset W.Being) (b : W.Being), b ∈ E → b ∈ C.affected t → W.party b → b ∈ C.electorate t j E

def E08_5_c4 : Prop :=
  (Lex.Polities.Models.mkT (Lex.Polities.Models.baseS 3)).Justified (Bool.true, Lex.Polities.Models.τ3) ∧ 0 < (Lex.Polities.Models.mkT (Lex.Polities.Models.baseS 3)).margin {1, 2} (Bool.false, 0) (Bool.true, 0) ∧ ¬(Lex.Polities.Models.mkT (Lex.Polities.Models.baseS 3)).Justified (Bool.false, 0)

def E08_5_fix : Prop :=
  E08_5_c1 ∧ E08_5_c2 ∧ E08_5_c3 ∧ E08_5_c4

theorem E08_5_fix_holds : E08_5_fix := by
  unfold E08_5_fix
  exact ⟨(by unfold E08_5_c1; exact @Lex.Migrate.PolitiesW.veto_by_remainder_rejected_W), (by unfold E08_5_c2; exact @Lex.Migrate.PolitiesW.border_change_rejected_W), (by unfold E08_5_c3; exact @Lex.Polities.remainder_votes), (by unfold E08_5_c4; exact @Lex.Polities.Models.s3_results)⟩

def E08_5 : Prop :=
  E08_5_fix ∧ NotDerived "the welfare rejection holds only below λ* = the part's total gain over the remainder's total loss"

def E08_5_gap : Prop := NotDerived "the welfare rejection holds only below λ* = the part's total gain over the remainder's total loss"

def E08_6_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (w0 : ℝ), (∀ b ∈ G, C.chance b = w0) → ∀ (l lE : C.Law) (m : C.State → ℝ), lE ∈ C.feasible → (∀ (s : C.State), ∀ b ∈ G, C.welfare lE s b = m s) → (∀ (s : C.State), ∑ b ∈ G, C.welfare l s b ≤ ↑G.card * m s) → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b = C.welfare lE s b) → (∃ s, ∃ b ∈ G, C.welfare l s b < m s) → C.Superior lE l ∧ ¬C.Justified l

def E08_6_c2 : Prop :=
  ∀ (μ : Finset (Fin 4) → ℝ),
    (∀ (S : Finset (Fin 4)), 0 ≤ μ S) →
      0 < μ {0, 1} →
        ∀ (φ : ℝ → ℝ),
          φ 0 < φ 1 →
            Lex.Majority.veilValue Lex.Elections.w4 μ φ (Lex.Majority.majorityOn Lex.Elections.one4 {1, 2, 3}) <
              Lex.Majority.veilValue Lex.Elections.w4 μ φ (Lex.Majority.majorityOn Lex.Elections.w4 {0, 1, 2})

def E08_6_c3 : Prop :=
  ∀ (V : Type) [inst : Fintype V] [inst_1 : DecidableEq V] (w : V → ℝ) (E : Finset V),
    (∀ v ∉ E, w v = 0) →
      ∀ (μ : Finset V → ℝ),
        (∀ (S : Finset V), 0 ≤ μ S) →
          ∀ (φ : ℝ → ℝ),
            Monotone φ →
              ∀ (f : Lex.Majority.Decision V),
                Lex.Majority.veilValue w μ φ f ≤ Lex.Majority.veilValue w μ φ (Lex.Majority.majorityOn w E)

def E08_6_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (terr : C.Level → Set Lex.Place), Lex.International.Territorial C terr → ∀ (t : C.Task) (j : C.Level) (E : Finset W.Being) (b : W.Being), b ∈ C.electorate t j E ↔ b ∈ E ∧ b ∈ C.affected t ∧ W.place b ∈ terr j ∧ W.party b

def E08_6_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (terr : C.Level → Set Lex.Place), Lex.International.Territorial C terr → ∀ (t : C.Task) (E : Finset W.Being) (b b' : W.Being), W.place b = W.place b' → b ∈ E → b' ∈ E → b ∈ C.affected t → b' ∈ C.affected t → W.party b → W.party b' → ∀ (j : C.Level), b ∈ C.electorate t j E ↔ b' ∈ C.electorate t j E

def E08_6 : Prop :=
  E08_6_c1 ∧ E08_6_c2 ∧ E08_6_c3 ∧ E08_6_c4 ∧ E08_6_c5

theorem E08_6_holds : E08_6 := by
  unfold E08_6
  exact ⟨(by unfold E08_6_c1; exact @Lex.Polities.equal_shares_superior), (by unfold E08_6_c2; exact @Lex.Elections.membership_worse), (by unfold E08_6_c3; exact @Lex.Elections.stake_majority_best), (by unfold E08_6_c4; exact @Lex.Polities.electorate_territorial), (by unfold E08_6_c5; exact @Lex.Polities.same_place_same_electorate)⟩

def E08_7_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (b : W.Being), l' ∈ C.feasible → C.Unharmed l l' b → (∀ (s : C.State), C.welfare l s b ≤ C.welfare l' s b) → (∃ s, C.welfare l s b < C.welfare l' s b) → ¬C.Justified l

def E08_7_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (b : W.Being), l' ∈ C.feasible → C.Unharmed l l' b → (∀ (s : C.State), C.welfare l s b ≤ C.welfare l' s b) → (∃ s, C.welfare l s b < C.welfare l' s b) → ¬C.Justified l

def E08_7_c3 : Prop :=
  ¬(Lex.Polities.Models.cM 0).ExAnteFreedom (Lex.Polities.Models.libM 0).competent (Lex.Polities.Models.libM 0).lift Bool.false ∧ ¬(Lex.Polities.Models.cM 0).WeighedFreedomStrict (Lex.Polities.Models.libM 0).competent (Lex.Polities.Models.libM 0).lift Bool.false ∧ ¬(Lex.Polities.Models.cM 0).Justified Bool.false ∧ Lex.BadMinority (Lex.Polities.Models.cM 0)

def E08_7_c4 : Prop :=
  (Lex.Polities.Models.cM 1).WeighedFreedomStrict (Lex.Polities.Models.libM 1).competent (Lex.Polities.Models.libM 1).lift Bool.false ∧ (Lex.Polities.Models.cM 1).Justified Bool.false

def E08_7 : Prop :=
  E08_7_c1 ∧ E08_7_c2 ∧ E08_7_c3 ∧ E08_7_c4

theorem E08_7_holds : E08_7 := by
  unfold E08_7
  exact ⟨(by unfold E08_7_c1; exact @Lex.Polities.stateless_not_justified), (by unfold E08_7_c2; exact @Lex.Contract.not_justified_of_unharmed), (by unfold E08_7_c3; exact @Lex.Polities.Models.m0_results), (by unfold E08_7_c4; exact @Lex.Polities.Models.m1_results)⟩

def E08_8_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (b : W.Being), l' ∈ C.feasible → C.Unharmed l l' b → (∀ (s : C.State), C.welfare l s b ≤ C.welfare l' s b) → (∃ s, C.welfare l s b < C.welfare l' s b) → ¬C.Justified l

def E08_8_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lF lK : C.Law) (b : W.Being), Lex.PersonalRights.ConductSuffices C lF lK b → lK ∈ C.feasible → ¬C.Justified lF

def E08_8 : Prop :=
  E08_8_c1 ∧ E08_8_c2

theorem E08_8_holds : E08_8 := by
  unfold E08_8
  exact ⟨(by unfold E08_8_c1; exact @Lex.Polities.stateless_not_justified), (by unfold E08_8_c2; exact @Lex.PersonalRights.forfeiture_rejected)⟩

def E08_9_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : Lex.Liberties C) (l : C.Law) (b : W.Being) (x : W.Liberty), ¬C.free l b x → L.lift l b x ∈ C.feasible → C.Unharmed l (L.lift l b x) b → (∀ (s : C.State), ¬L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b) → (∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) → ¬C.ExAnteFreedom L.competent L.lift l

def E08_9_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : Lex.Liberties C) (l : C.Law) (b : W.Being) (x : W.Liberty), ¬C.free l b x → L.lift l b x ∈ C.feasible → C.Unharmed l (L.lift l b x) b → (∀ (s : C.State), ¬L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b) → ¬C.WeighedFreedomStrict L.competent L.lift l

def E08_9_c3 : Prop :=
  ¬(Lex.Polities.Models.cM 0).ExAnteFreedom (Lex.Polities.Models.libM 0).competent (Lex.Polities.Models.libM 0).lift Bool.false ∧ ¬(Lex.Polities.Models.cM 0).WeighedFreedomStrict (Lex.Polities.Models.libM 0).competent (Lex.Polities.Models.libM 0).lift Bool.false ∧ ¬(Lex.Polities.Models.cM 0).Justified Bool.false ∧ Lex.BadMinority (Lex.Polities.Models.cM 0)

def E08_9_c4 : Prop :=
  (Lex.Polities.Models.cM 1).WeighedFreedomStrict (Lex.Polities.Models.libM 1).competent (Lex.Polities.Models.libM 1).lift Bool.false ∧ (Lex.Polities.Models.cM 1).Justified Bool.false

def E08_9 : Prop :=
  E08_9_c1 ∧ E08_9_c2 ∧ E08_9_c3 ∧ E08_9_c4

theorem E08_9_holds : E08_9 := by
  unfold E08_9
  exact ⟨(by unfold E08_9_c1; exact @Lex.Polities.dual_ban_rejected), (by unfold E08_9_c2; exact @Lex.International.ban_fails_freedom_step), (by unfold E08_9_c3; exact @Lex.Polities.Models.m0_results), (by unfold E08_9_c4; exact @Lex.Polities.Models.m1_results)⟩

open scoped Classical in

def E08_10_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : Lex.Liberties C) (l : C.Law) (b : W.Being) (x : W.Liberty),
    ¬C.free l b x →
      L.lift l b x ∈ C.feasible →
        (∀ (s : C.State), C.welfare l s b ≤ C.welfare (L.lift l b x) s b) →
          ∀ (τ : ℝ),
            (∀ (T : ℕ),
                W.gen b ≤ T →
                  ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare (L.lift l b x) c) ≤
                    C.chance b * τ) →
              τ ≤ C.expWelfare (L.lift l b x) b - C.expWelfare l b → ¬C.WeighedFreedomStrict L.competent L.lift l

def E08_10_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : Lex.Liberties C) (l : C.Law) (b : W.Being) (x : W.Liberty), ¬C.free l b x → L.lift l b x ∈ C.feasible → C.Unharmed l (L.lift l b x) b → (∀ (s : C.State), ¬L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b) → ¬C.WeighedFreedomStrict L.competent L.lift l

def E08_10_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lB lK : C.Law) (b : W.Being), lK ∈ C.feasible → C.Unharmed lB lK b → (∀ (s : C.State), C.welfare lB s b ≤ C.welfare lK s b) → (∃ s, C.welfare lB s b < C.welfare lK s b) → ¬C.Justified lB

def E08_10_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lE : C.Law) (R : Finset W.Being) (e : ℝ) (base loss : C.State → W.Being → ℝ), C.ExitCap lN lE R e base loss → ∀ (g : W.Being), W.actor g → R.Nonempty → (∀ (s : C.State), C.bad s g → ∀ r ∈ R, e < loss s r) → C.Superior lE lN

def E08_10_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lE : C.Law) (R : Finset W.Being) (e : ℝ) (base loss : C.State → W.Being → ℝ), C.ExitCap lN lE R e base loss → (∃ s, ∃ r ∈ R, e < loss s r) → C.Superior lE lN

def E08_10 : Prop :=
  E08_10_c1 ∧ E08_10_c2 ∧ E08_10_c3 ∧ E08_10_c4 ∧ E08_10_c5

theorem E08_10_holds : E08_10 := by
  unfold E08_10
  exact ⟨(by unfold E08_10_c1; exact @Lex.Polities.leave_fails_weighing), (by unfold E08_10_c2; exact @Lex.International.ban_fails_freedom_step), (by unfold E08_10_c3; exact @Lex.Polities.charge_beats_ban), (by unfold E08_10_c4; exact @Lex.Contract.ExitCap.hirschman), (by unfold E08_10_c5; exact @Lex.Contract.ExitCap.superior)⟩

def E08_11_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) (inst : Fintype ι) (E : Lex.International.Economy ι) (pol : W.Being → Option ι) (lN lT lU : C.Law) (a : ι → ℝ), Lex.International.Unenforced C E pol lN lU a → Lex.International.ClimateLaws C E pol lN lT → ∀ (s : C.State) (b : W.Being), C.welfare lU s b = C.welfare lN s b

def E08_11_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) (inst : Fintype ι) (_inst : Nonempty ι) (E : Lex.International.Economy ι) (pol : W.Being → Option ι) (lN lT lU : C.Law) (a : ι → ℝ), Lex.International.Unenforced C E pol lN lU a → Lex.International.ClimateLaws C E pol lN lT → (∃ i, E.n i * E.β i < E.B) → (∃ b i, pol b = Option.some i) → Nonempty C.State → lT ∈ C.feasible → ¬C.Justified lU

def E08_11_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) (inst : Fintype ι) (_inst : Nonempty ι) (E : Lex.International.Economy ι) (pol : W.Being → Option ι) (lN lT : C.Law), Lex.International.ClimateLaws C E pol lN lT → (∃ i, E.n i * E.β i < E.B) → (∃ b i, pol b = Option.some i) → Nonempty C.State → lT ∈ C.feasible → ¬C.Justified lN

def E08_11_c4 : Prop :=
  Lex.International.Models.E2.U Lex.International.Models.E2.aE 0 < Lex.International.Models.E2.U Lex.International.Models.E2.aN 0

def E08_11_c5 : Prop :=
  (Lex.International.Models.climC {0, 1}).Justified 0 ∧ (Lex.International.Models.climC {0, 1}).Justified 1

def E08_11_c6 : Prop :=
  ∀ (b c : ℝ) (k : ℕ) (N : ℝ), ↑k * b < c → N * b - c < (N - ↑k) * b

def E08_11_c7 : Prop :=
  ∀ (b c m N : ℝ) (k : ℕ), 0 < b → ↑k * b < c → m * b ≤ N * b - c → ↑k < N - m

def E08_11_c8 : Prop :=
  ∀ (κ : Type) [inst : Fintype κ] (E : Lex.International.Economy κ) (i : κ) (R x : ℝ),
    E.charged i R x ≤ E.charged i R (E.aE i)

def E08_11_c9 : Prop :=
  ∀ (κ β δ d : ℝ), 0 < κ → δ < 1 → 0 < d → ((1 - δ) * (κ * d ^ 2) ≤ δ * (β * d) ↔ d ≤ δ * β / ((1 - δ) * κ))

def E08_11 : Prop :=
  E08_11_c1 ∧ E08_11_c2 ∧ E08_11_c3 ∧ E08_11_c4 ∧ E08_11_c5 ∧ E08_11_c6 ∧ E08_11_c7 ∧ E08_11_c8 ∧ E08_11_c9

theorem E08_11_holds : E08_11 := by
  unfold E08_11
  exact ⟨(by unfold E08_11_c1; exact @Lex.International.Unenforced.same_as_nash), (by unfold E08_11_c2; exact @Lex.International.Unenforced.not_justified), (by unfold E08_11_c3; exact @Lex.International.ClimateLaws.not_justified), (by unfold E08_11_c4; exact @Lex.International.Models.transfers_needed), (by unfold E08_11_c5; exact @Lex.International.Models.climate_needs_enforcement), (by unfold E08_11_c6; exact @Lex.GlobalGoods.barrett_paradox), (by unfold E08_11_c7; exact @Lex.GlobalGoods.large_gain_small_coalition), (by unfold E08_11_c8; exact @Lex.GlobalGoods.summation_treaty), (by unfold E08_11_c9; exact @Lex.Treaties.depth_limit)⟩

def E08_12_c1 : Prop :=
  ∀ (h : ℝ), Lex.GlobalGoods.adjustment h 0 = 0

def E08_12_c2 : Prop :=
  ∀ (h t : ℝ), 0 < t → Lex.GlobalGoods.adjustment h 0 < t

def E08_12_c3 : Prop :=
  ∀ (α pw t : ℝ), Lex.International.tariffSurplus α pw t = Lex.International.tariffSurplus α pw 0 - t ^ 2

def E08_12_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lR lC : C.Law) (SF : C.State → ℝ), Lex.International.TradeLaws C G lR lC SF → G.Nonempty → Nonempty C.State → lC ∈ C.feasible → ¬C.Justified lR

def E08_12_c5 : Prop :=
  ∀ (b c : ℝ),
    b < c →
      ∀ (k : ℕ),
        c ≤ ↑(k + 1) * b ∧ Lex.GlobalGoods.outsiderPay b c k ≤ Lex.GlobalGoods.memberPay b c (k + 1) ↔
          ↑k * b < c ∧ c ≤ (↑k + 1) * b

def E08_12_c6 : Prop :=
  ∀ (κ : Type) [inst : Fintype κ] (E : Lex.International.Economy κ) (i : κ) (R x : ℝ),
    E.charged i R x ≤ E.charged i R (E.aE i)

def E08_12 : Prop :=
  E08_12_c1 ∧ E08_12_c2 ∧ E08_12_c3 ∧ E08_12_c4 ∧ E08_12_c5 ∧ E08_12_c6

theorem E08_12_holds : E08_12 := by
  unfold E08_12
  exact ⟨(by unfold E08_12_c1; exact @Lex.GlobalGoods.adjustment_clean), (by unfold E08_12_c2; exact @Lex.GlobalGoods.club_tariff_on_clean), (by unfold E08_12_c3; exact @Lex.International.tariff_loss), (by unfold E08_12_c4; exact @Lex.International.TradeLaws.not_justified), (by unfold E08_12_c5; exact @Lex.GlobalGoods.stable_iff), (by unfold E08_12_c6; exact @Lex.GlobalGoods.summation_treaty)⟩

def E08_13_c1 : Prop :=
  ∀ (c h b : ℝ), Lex.TradeII.mWorld c h h b = ((c - h) ^ 2 - (b - h) ^ 2) / 3

def E08_13_c2 : Prop :=
  ∀ (c h : ℝ), Lex.TradeII.supply2 c h 0 - Lex.TradeII.supply2 c h h = 2 * h / 3

def E08_13_c3 : Prop :=
  ∀ (c h g₁ g₂ : ℝ), Lex.TradeII.mWorld c h g₁ g₂ ≤ Lex.TradeII.mWorld c h h h ∧ (Lex.TradeII.mWorld c h g₁ g₂ = Lex.TradeII.mWorld c h h h ↔ g₁ = h ∧ g₂ = h)

def E08_13_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lB lH : C.Law) (κ : C.State → ℝ) (c h b lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lH ∈ C.feasible → (∀ (s : C.State), ∀ x ∉ G, C.welfare lB s x ≤ C.welfare lH s x) → (∀ (s : C.State), C.total G lB s = κ s + Lex.TradeII.mWorld c h h b) → (∀ (s : C.State), C.total G lH s = κ s + Lex.TradeII.mWorld c h h h) → (∀ (s : C.State), C.lossOf G lB lH s ≤ M) → Max.max (lam - 1) 0 * M < Lex.TradeII.mWorld c h h h - Lex.TradeII.mWorld c h h b → ¬C.Justified lB

def E08_13_c5 : Prop :=
  ∀ (c h : ℝ), Lex.TradeII.mWorld c h h 0 = Lex.TradeII.mWorld c h 0 0

def E08_13_c6 : Prop :=
  ∀ (c h f g : ℝ), Lex.TradeII.mWorld c h g f ≤ Lex.TradeII.mWorld c h ((h + f) / 2) f

def E08_13_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lR lK : C.Law) (κ : C.State → ℝ) (c h f lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lK ∈ C.feasible → (∀ (s : C.State), ∀ x ∉ G, C.welfare lR s x ≤ C.welfare lK s x) → (∀ (s : C.State), C.total G lR s = κ s + Lex.TradeII.mWorld c h 0 f) → (∀ (s : C.State), C.total G lK s = κ s + Lex.TradeII.mWorld c h h f) → (∀ (s : C.State), C.lossOf G lR lK s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (Lex.TradeII.mWorld c h h f - Lex.TradeII.mWorld c h 0 f) → ¬C.Justified lR

def E08_13_c8 : Prop :=
  ∀ (A b c a h f : ℝ), 0 < b → 0 < c → 0 < a → ∀ (g : ℝ), Lex.ExportRenewal.lWorld A b c a h g f ≤ Lex.ExportRenewal.lWorld A b c a h (Lex.ExportRenewal.exportCharge a b h f) f

def E08_13_c9 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lg lB : C.Law) (κ : C.State → ℝ) (A b c a h f g lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lB ∈ C.feasible → (∀ (s : C.State), ∀ x ∉ G, C.welfare lg s x ≤ C.welfare lB s x) → (∀ (s : C.State), C.total G lg s = κ s + Lex.ExportRenewal.lWorld A b c a h g f) → (∀ (s : C.State), C.total G lB s = κ s + Lex.ExportRenewal.lWorld A b c a h (Lex.ExportRenewal.exportCharge a b h f) f) → (∀ (s : C.State), C.lossOf G lg lB s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (Lex.ExportRenewal.lWorld A b c a h (Lex.ExportRenewal.exportCharge a b h f) f - Lex.ExportRenewal.lWorld A b c a h g f) → ¬C.Justified lg

def E08_13 : Prop :=
  E08_13_c1 ∧ E08_13_c2 ∧ E08_13_c3 ∧ E08_13_c4 ∧ E08_13_c5 ∧ E08_13_c6 ∧ E08_13_c7 ∧ E08_13_c8 ∧ E08_13_c9

theorem E08_13_holds : E08_13 := by
  unfold E08_13
  exact ⟨(by unfold E08_13_c1; exact @Lex.TradeII.border_adjustment), (by unfold E08_13_c2; exact @Lex.TradeII.leakage), (by unfold E08_13_c3; exact @Lex.TradeII.harm_charge_best), (by unfold E08_13_c4; exact @Lex.Migrate.TradeIIW.border_charge_not_justified_W), (by unfold E08_13_c5; exact @Lex.TradeII.rebate_neutral), (by unfold E08_13_c6; exact @Lex.QuickWins.export_charge_best), (by unfold E08_13_c7; exact @Lex.Migrate.QuickWinsW.rebate_not_justified_W), (by unfold E08_13_c8; exact @Lex.ExportRenewal.export_charge_best), (by unfold E08_13_c9; exact @Lex.Migrate.ExportRenewalW.charge_not_justified_W)⟩

def E08_14_c1 : Prop :=
  ∀ (a₁ a₂ b₁ b₂ qA₁ qA₂ qB₁ qB₂ : ℝ), 0 < a₁ → 0 < a₂ → 0 < b₁ → 0 < b₂ → a₁ * b₂ < a₂ * b₁ → 0 ≤ qA₁ → 0 < qA₂ → 0 < qB₁ → 0 ≤ qB₂ → ∃ pA₁ pA₂ pB₁ pB₂, 0 ≤ pA₁ ∧ 0 ≤ pA₂ ∧ 0 ≤ pB₁ ∧ 0 ≤ pB₂ ∧ a₁ * pA₁ + a₂ * pA₂ = a₁ * qA₁ + a₂ * qA₂ ∧ b₁ * pB₁ + b₂ * pB₂ = b₁ * qB₁ + b₂ * qB₂ ∧ pA₁ + pB₁ = qA₁ + qB₁ ∧ qA₂ + qB₂ < pA₂ + pB₂

def E08_14_c2 : Prop :=
  ∀ (a₁ a₂ b₁ b₂ qA₁ qA₂ qB₁ qB₂ : ℝ), 0 < a₁ → 0 < a₂ → 0 < b₁ → 0 < b₂ → a₁ * b₂ < a₂ * b₁ → 0 ≤ qA₁ → 0 < qA₂ → 0 < qB₁ → 0 ≤ qB₂ → ∀ (uA uB : ℝ → ℝ → ℝ), (∀ (x : ℝ), StrictMono (uA x)) → (∀ (x : ℝ), StrictMono (uB x)) → ∃ pA₁ pA₂ pB₁ pB₂ cA₁ cA₂ cB₁ cB₂, 0 ≤ pA₁ ∧ 0 ≤ pA₂ ∧ 0 ≤ pB₁ ∧ 0 ≤ pB₂ ∧ a₁ * pA₁ + a₂ * pA₂ = a₁ * qA₁ + a₂ * qA₂ ∧ b₁ * pB₁ + b₂ * pB₂ = b₁ * qB₁ + b₂ * qB₂ ∧ cA₁ + cB₁ = pA₁ + pB₁ ∧ cA₂ + cB₂ = pA₂ + pB₂ ∧ uA qA₁ qA₂ < uA cA₁ cA₂ ∧ uB qB₁ qB₂ < uB cB₁ cB₂

def E08_14_c3 : Prop :=
  ∀ (α pw t : ℝ), Lex.International.tariffSurplus α pw t = Lex.International.tariffSurplus α pw 0 - t ^ 2

def E08_14_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lR lC : C.Law) (SF : C.State → ℝ), Lex.International.TradeLaws C G lR lC SF → G.Nonempty → Nonempty C.State → lC ∈ C.feasible → ¬C.Justified lR

def E08_14_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lR lF : C.Law) (t : ℝ), (∀ (s : C.State) (b : W.Being), t ≤ C.welfare lR s b) → (∃ s b, C.welfare lF s b < t) → ¬C.Superior lF lR

def E08_14_c6 : Prop :=
  ¬Lex.Markets.marketC.Justified Lex.Markets.lAutarky

def E08_14_c7 : Prop :=
  ∀ (a t : ℝ), Lex.TradeII.worldSurplus a t = Lex.TradeII.worldSurplus a 0 - t ^ 2 / 4

def E08_14_c8 : Prop :=
  ∀ (a t : ℝ), Lex.TradeII.homeSurplus a t ≤ Lex.TradeII.homeSurplus a (a / 3)

def E08_14_c9 : Prop :=
  ∀ (a : ℝ), 0 < a → Lex.TradeII.homeSurplus a 0 < Lex.TradeII.homeSurplus a (a / 3)

def E08_14_c10 : Prop :=
  ∀ (a t : ℝ), Lex.TradeII.foreignSurplus a 0 - Lex.TradeII.foreignSurplus a t - (Lex.TradeII.homeSurplus a t - Lex.TradeII.homeSurplus a 0) = t ^ 2 / 4

def E08_14_c11 : Prop :=
  ∀ (a t : ℝ), Lex.TradeII.homeSurplus a t - Lex.TradeII.homeSurplus a 0 = Lex.TradeII.totGain a t - t ^ 2 / 8

def E08_14_c12 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lT lF : C.Law) (κ : C.State → ℝ) (a t lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lF ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lT s b ≤ C.welfare lF s b) → (∀ (s : C.State), C.total G lT s = κ s + Lex.TradeII.worldSurplus a t) → (∀ (s : C.State), C.total G lF s = κ s + Lex.TradeII.worldSurplus a 0) → (∀ (s : C.State), C.lossOf G lT lF s ≤ M) → Max.max (lam - 1) 0 * M < Lex.TradeII.worldSurplus a 0 - Lex.TradeII.worldSurplus a t → ¬C.Justified lT

def E08_14_c13 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (l l' : C.Law) (_inst : Nonempty C.State) (κ : C.State → ℝ) (x y : ℝ), C.BoundedTransfers G → l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s = κ s + x) → (∀ (s : C.State), C.total G l' s = κ s + y) → x < y → ¬C.Justified l

def E08_14_c14 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lN lB : C.Law) (κ : C.State → ℝ) (a t lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lB ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lB s b) → (∀ (s : C.State), C.total G lN s = κ s + (Lex.TradeII.payoff a t t + Lex.TradeII.payoff a t t)) → (∀ (s : C.State), C.total G lB s = κ s + (Lex.TradeII.payoff a 0 0 + Lex.TradeII.payoff a 0 0)) → (∀ (s : C.State), C.lossOf G lN lB s ≤ M) → Max.max (lam - 1) 0 * M < Lex.TradeII.payoff a 0 0 + Lex.TradeII.payoff a 0 0 - (Lex.TradeII.payoff a t t + Lex.TradeII.payoff a t t) → ¬C.Justified lN

def E08_14_c15 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lM lF : C.Law) (κ : C.State → ℝ) (a b t lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lF ∈ C.feasible → (∀ (s : C.State), ∀ x ∉ G, C.welfare lM s x ≤ C.welfare lF s x) → (∀ (s : C.State), C.total G lM s = κ s + (Lex.TradeII.worldSurplus a t + Lex.TradeII.exportWorld b t)) → (∀ (s : C.State), C.total G lF s = κ s + (Lex.TradeII.worldSurplus a 0 + Lex.TradeII.exportWorld b 0)) → (∀ (s : C.State), C.lossOf G lM lF s ≤ M) → Max.max (lam - 1) 0 * M < Lex.TradeII.worldSurplus a 0 + Lex.TradeII.exportWorld b 0 - (Lex.TradeII.worldSurplus a t + Lex.TradeII.exportWorld b t) → ¬C.Justified lM

def E08_14_c16 : Prop :=
  ∀ (a e : ℝ), 0 < e → e < a → Lex.CounterIntl.totalT a e 0 < Lex.CounterIntl.totalT a e (e / 2) ∧ Lex.CounterIntl.totalT a e (e / 2) - Lex.CounterIntl.totalT a e 0 = e ^ 2 / 4 ∧ 0 < a - 2 * (e / 2)

def E08_14_c17 : Prop :=
  ∀ (a e : ℝ), 0 < e → ∀ (t : ℝ), Lex.CounterIntl.totalT a e t < Lex.CounterIntl.totalC a e e

def E08_14_c18 : Prop :=
  Lex.Contract.Justified (W := Lex.Worlds.pers 3 Lex.Worlds.Trans3.kdH Lex.Worlds.Trans3.hnaH) (Lex.Worlds.mk3 Unit Bool Unit Lex.TradeII.Models.wNT (fun x x_1 x_2 => ()) fun x x_1 => True) Bool.true ∧ ∀ (T : ℕ), Lex.Contract.value (W := Lex.Worlds.pers 3 Lex.Worlds.Trans3.kdH Lex.Worlds.Trans3.hnaH) (Lex.Worlds.mk3 Unit Bool Unit Lex.TradeII.Models.wNT (fun x x_1 x_2 => ()) fun x x_1 => True) T id Bool.true < Lex.Contract.value (W := Lex.Worlds.pers 3 Lex.Worlds.Trans3.kdH Lex.Worlds.Trans3.hnaH) (Lex.Worlds.mk3 Unit Bool Unit Lex.TradeII.Models.wNT (fun x x_1 x_2 => ()) fun x x_1 => True) T id Bool.false

def E08_14_c19 : Prop :=
  Lex.International.Models.tradeUC.Justified Bool.false ∧ Lex.International.Models.tradeUC.Justified Bool.true

def E08_14 : Prop :=
  E08_14_c1 ∧ E08_14_c2 ∧ E08_14_c3 ∧ E08_14_c4 ∧ E08_14_c5 ∧ E08_14_c6 ∧ E08_14_c7 ∧ E08_14_c8 ∧ E08_14_c9 ∧ E08_14_c10 ∧ E08_14_c11 ∧ E08_14_c12 ∧ E08_14_c13 ∧ E08_14_c14 ∧ E08_14_c15 ∧ E08_14_c16 ∧ E08_14_c17 ∧ E08_14_c18 ∧ E08_14_c19

theorem E08_14_holds : E08_14 := by
  unfold E08_14
  exact ⟨(by unfold E08_14_c1; exact @Lex.International.ricardo), (by unfold E08_14_c2; exact @Lex.International.gains_from_trade), (by unfold E08_14_c3; exact @Lex.International.tariff_loss), (by unfold E08_14_c4; exact @Lex.International.TradeLaws.not_justified), (by unfold E08_14_c5; exact @Lex.International.uncompensated_not_superior), (by unfold E08_14_c6; exact @Lex.Markets.autarky_not_justified), (by unfold E08_14_c7; exact @Lex.TradeII.world_loss), (by unfold E08_14_c8; exact @Lex.TradeII.optimal_tariff), (by unfold E08_14_c9; exact @Lex.TradeII.large_polity_gains), (by unfold E08_14_c10; exact @Lex.TradeII.loss_exceeds_gain), (by unfold E08_14_c11; exact @Lex.TradeII.home_decomp), (by unfold E08_14_c12; exact @Lex.Migrate.TradeIIW.largeTariff_not_justified_W), (by unfold E08_14_c13; exact @Lex.Contract.BoundedTransfers.not_justified_of_total), (by unfold E08_14_c14; exact @Lex.Migrate.TradeIIW.nashTariffs_not_justified_W), (by unfold E08_14_c15; exact @Lex.Migrate.TradeIIW.manipulation_not_justified_W), (by unfold E08_14_c16; exact @Lex.CounterIntl.tariff_raises_total), (by unfold E08_14_c17; exact @Lex.CounterIntl.charge_beats_tariff), (by unfold E08_14_c18; exact @Lex.TradeII.Models.tariff_needs_transfers), (by unfold E08_14_c19; exact @Lex.International.Models.trade_needs_compensation)⟩

def E08_15_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lT lF : C.Law) (κ : C.State → ℝ) (a t lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lF ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lT s b ≤ C.welfare lF s b) → (∀ (s : C.State), C.total G lT s = κ s + Lex.TradeII.worldSurplus a t) → (∀ (s : C.State), C.total G lF s = κ s + Lex.TradeII.worldSurplus a 0) → (∀ (s : C.State), C.lossOf G lT lF s ≤ M) → Max.max (lam - 1) 0 * M < Lex.TradeII.worldSurplus a 0 - Lex.TradeII.worldSurplus a t → ¬C.Justified lT

open scoped Classical in

def E08_15_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x : W.Being),
    W.actor x →
      ∀ (lK lCap : C.Law) (g H c : ℝ),
        (∀ (s : C.State) (b : W.Being), C.welfare lK s b = if C.bad s x then g - H else g) →
          (∀ (s : C.State) (b : W.Being), C.welfare lCap s b = g - c) →
            c * C.mass < C.pBad x * H → lCap ∈ C.feasible → ¬C.Justified lK

open scoped Classical in

def E08_15_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x : W.Being),
    W.actor x →
      ∀ (lK lCap : C.Law) (g H c : ℝ),
        (∀ (s : C.State) (b : W.Being), C.welfare lK s b = if C.bad s x then g - H else g) →
          (∀ (s : C.State) (b : W.Being), C.welfare lCap s b = g - c) →
            c * C.mass < C.pBad x * H → C.Superior lCap lK

def E08_15 : Prop :=
  E08_15_c1 ∧ E08_15_c2 ∧ E08_15_c3

theorem E08_15_holds : E08_15 := by
  unfold E08_15
  exact ⟨(by unfold E08_15_c1; exact @Lex.Migrate.TradeIIW.largeTariff_not_justified_W), (by unfold E08_15_c2; exact @Lex.AIGovernance.export_rule_not_justified), (by unfold E08_15_c3; exact @Lex.Bottlenecks.capability_rule_superior)⟩

def E08_16_c1 : Prop :=
  ∀ (x₁ x₂ : ℝ), Lex.TradeII.supplyCost x₁ x₂ = (x₁ + x₂) ^ 2 / 4 + (x₁ - x₂) ^ 2 / 4

def E08_16_c2 : Prop :=
  ∀ (x₁ x₂ : ℝ), Lex.TradeII.supplyCost ((x₁ + x₂) / 2) ((x₁ + x₂) / 2) ≤ Lex.TradeII.supplyCost x₁ x₂ ∧ (Lex.TradeII.supplyCost ((x₁ + x₂) / 2) ((x₁ + x₂) / 2) = Lex.TradeII.supplyCost x₁ x₂ ↔ x₁ = x₂)

def E08_16_c3 : Prop :=
  ∀ (p t₁ t₂ : ℝ), p - t₁ + (p - t₂) = p - (t₁ + t₂) / 2 + (p - (t₁ + t₂) / 2) ∧ Lex.TradeII.supplyCost (p - t₁) (p - t₂) - Lex.TradeII.supplyCost (p - (t₁ + t₂) / 2) (p - (t₁ + t₂) / 2) = (t₁ - t₂) ^ 2 / 4

def E08_16_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lD lM : C.Law) (κ : C.State → ℝ) (p t₁ t₂ lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lM ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lD s b ≤ C.welfare lM s b) → (∀ (s : C.State), C.total G lD s = κ s + -Lex.TradeII.supplyCost (p - t₁) (p - t₂)) → (∀ (s : C.State), C.total G lM s = κ s + -Lex.TradeII.supplyCost (p - (t₁ + t₂) / 2) (p - (t₁ + t₂) / 2)) → (∀ (s : C.State), C.lossOf G lD lM s ≤ M) → Max.max (lam - 1) 0 * M < Lex.TradeII.supplyCost (p - t₁) (p - t₂) - Lex.TradeII.supplyCost (p - (t₁ + t₂) / 2) (p - (t₁ + t₂) / 2) → ¬C.Justified lD

def E08_16 : Prop :=
  E08_16_c1 ∧ E08_16_c2 ∧ E08_16_c3 ∧ E08_16_c4

theorem E08_16_holds : E08_16 := by
  unfold E08_16
  exact ⟨(by unfold E08_16_c1; exact @Lex.TradeII.discrimination_cost), (by unfold E08_16_c2; exact @Lex.TradeII.mfn_cheapest), (by unfold E08_16_c3; exact @Lex.TradeII.discrimination_extra), (by unfold E08_16_c4; exact @Lex.Migrate.TradeIIW.discrimination_not_justified_W)⟩

def E08_17_c1 : Prop :=
  ∀ (α pw d : ℝ), Lex.International.tariffSurplus α (pw - d) 0 - Lex.International.tariffSurplus α pw 0 = d * (α - 2 * pw) + d ^ 2

def E08_17_c2 : Prop :=
  ∀ (α pw d : ℝ), 2 * pw ≤ α → 0 < d → Lex.International.tariffSurplus α pw 0 < Lex.International.tariffSurplus α (pw - d) 0

def E08_17_c3 : Prop :=
  ∀ (δ πP πD πM q : ℝ), 0 ≤ δ → δ < 1 → 0 ≤ q → πP < 0 → 0 ≤ πD → Lex.Antitrust.stream δ πD < Lex.Antitrust.predValue δ πP πD πM q → 0 < q ∧ πD < πM

def E08_17_c4 : Prop :=
  ∀ (δ πP πD πM q : ℝ), δ < 1 → (Lex.Antitrust.stream δ πD < Lex.Antitrust.predValue δ πP πD πM q ↔ (1 - δ) * (πD - πP) < δ * q * (πM - πD))

def E08_17_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lD lF : C.Law) (κ : C.State → ℝ) (α pw t lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lF ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lD s b ≤ C.welfare lF s b) → (∀ (s : C.State), C.total G lD s = κ s + Lex.International.tariffSurplus α pw t) → (∀ (s : C.State), C.total G lF s = κ s + Lex.International.tariffSurplus α pw 0) → (∀ (s : C.State), C.lossOf G lD lF s ≤ M) → Max.max (lam - 1) 0 * M < Lex.International.tariffSurplus α pw 0 - Lex.International.tariffSurplus α pw t → ¬C.Justified lD

def E08_17 : Prop :=
  E08_17_c1 ∧ E08_17_c2 ∧ E08_17_c3 ∧ E08_17_c4 ∧ E08_17_c5

theorem E08_17_holds : E08_17 := by
  unfold E08_17
  exact ⟨(by unfold E08_17_c1; exact @Lex.TradeII.lower_price_gain), (by unfold E08_17_c2; exact @Lex.TradeII.lower_price_gain_pos), (by unfold E08_17_c3; exact @Lex.TradeII.dumping_needs_recoupment), (by unfold E08_17_c4; exact @Lex.TradeII.dumping_predatory_iff), (by unfold E08_17_c5; exact @Lex.Migrate.TradeIIW.duty_not_justified_W)⟩

def E08_18_c1 : Prop :=
  ∀ (α pw t : ℝ), (pw + t) ^ 2 / 2 - pw ^ 2 / 2 - ((α - pw) ^ 2 / 2 - (α - (pw + t)) ^ 2 / 2) + t * (α - (pw + t) - (pw + t)) = -t ^ 2 ∧ (pw + t) ^ 2 / 2 - pw ^ 2 / 2 = t * pw + t ^ 2 / 2

def E08_18_c2 : Prop :=
  ∀ (α pw t : ℝ), Lex.International.tariffSurplus α pw 0 - Lex.International.tariffSurplus α pw t = t ^ 2

def E08_18_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lS lC : C.Law) (κ : C.State → ℝ) (α pw t lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lC ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b ≤ C.welfare lC s b) → (∀ (s : C.State), C.total G lS s = κ s + Lex.International.tariffSurplus α pw t) → (∀ (s : C.State), C.total G lC s = κ s + Lex.International.tariffSurplus α pw 0) → (∀ (s : C.State), C.lossOf G lS lC s ≤ M) → Max.max (lam - 1) 0 * M < Lex.International.tariffSurplus α pw 0 - Lex.International.tariffSurplus α pw t → ¬C.Justified lS

def E08_18_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lR lE : C.Law) (high : C.State → Prop) (n : W.Being → ℝ), Lex.Treaties.Escape C lR lE high n → (∃ s, high s ∧ ∃ b, n b < C.welfare lE s b) → lE ∈ C.feasible → ¬C.Justified lR

def E08_18_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lR lE : C.Law) (high : C.State → Prop) (n : W.Being → ℝ), Lex.Treaties.Escape C lR lE high n → (∃ s, high s ∧ ∃ b, n b < C.welfare lE s b) → lE ∈ C.feasible → ¬C.Justified lR

def E08_18 : Prop :=
  E08_18_c1 ∧ E08_18_c2 ∧ E08_18_c3 ∧ E08_18_c4 ∧ E08_18_c5

theorem E08_18_holds : E08_18 := by
  unfold E08_18
  exact ⟨(by unfold E08_18_c1; exact @Lex.TradeII.safeguard_parts), (by unfold E08_18_c2; exact @Lex.TradeII.safeguard_by_transfer), (by unfold E08_18_c3; exact @Lex.Migrate.TradeIIW.safeguard_not_justified_W), (by unfold E08_18_c4; exact @Lex.TradeII.escape_clause_not_justified), (by unfold E08_18_c5; exact @Lex.Treaties.Escape.not_justified)⟩

def E08_19_c1 : Prop :=
  ∀ (π h k : ℝ), 0 < π → ((∀ (g : ℝ), 0 < g - π * k ↔ h < g) ↔ k = h / π)

def E08_19_c2 : Prop :=
  ∀ (π h k : ℝ), 0 < π → ((∀ (g : ℝ), 0 < g - π * k ↔ h < g) ↔ k = h / π)

def E08_19_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (H R : Finset W.Being) (lP lT : C.Law) (σ : ℝ), (∀ (s : C.State), ∀ b ∈ H, b ∉ R → C.welfare lP s b = C.welfare lT s b - σ) → (∀ (s : C.State) (b : W.Being), b ∉ H ∨ b ∈ R → C.welfare lP s b = C.welfare lT s b) → 0 < σ → (∃ b ∈ H, b ∉ R) → lT ∈ C.feasible → C.Superior lT lP ∧ ¬C.Justified lP

def E08_19_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (H R : Finset W.Being) (lP lT : C.Law) (σ : ℝ), (∀ (s : C.State), ∀ b ∈ H, b ∉ R → C.welfare lP s b = C.welfare lT s b - σ) → (∀ (s : C.State) (b : W.Being), b ∉ H ∨ b ∈ R → C.welfare lP s b = C.welfare lT s b) → 0 < σ → (∃ b ∈ H, b ∉ R) → lT ∈ C.feasible → C.Superior lT lP ∧ ¬C.Justified lP

def E08_19 : Prop :=
  E08_19_c1 ∧ E08_19_c2 ∧ E08_19_c3 ∧ E08_19_c4

theorem E08_19_holds : E08_19 := by
  unfold E08_19
  exact ⟨(by unfold E08_19_c1; exact @Lex.TradeII.trade_retaliation_level), (by unfold E08_19_c2; exact @Lex.Treaties.proportionate_unique), (by unfold E08_19_c3; exact @Lex.TradeII.trade_retaliation_targeted), (by unfold E08_19_c4; exact @Lex.Treaties.targeted_countermeasure)⟩

def E08_20_c1 : Prop :=
  ∀ (ρ : ℝ), Lex.Majority.panelErr ρ = 3 * ρ ^ 2 - 2 * ρ ^ 3

def E08_20_c2 : Prop :=
  ∀ (ρ : ℝ), 0 < ρ → ρ < 1 / 2 → Lex.Majority.panelErr ρ < ρ

def E08_20_c3 : Prop :=
  ∀ (ρ q : ℝ), 0 < ρ → ρ < 1 / 2 → ρ ≤ q → Lex.Majority.panelErr ρ < q

def E08_20_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W), Lex.BadMinority C → ∀ (j : W.Being), W.actor j → Lex.Majority.panelErr (C.pBad j / ∑ s ∈ C.states, C.prob s) < C.pBad j / ∑ s ∈ C.states, C.prob s

def E08_20_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), R.Progressive → R.Worth → C.Superior l' l

def E08_20_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), R.Progressive → R.Worth → C.Superior l' l

def E08_20 : Prop :=
  E08_20_c1 ∧ E08_20_c2 ∧ E08_20_c3 ∧ E08_20_c4 ∧ E08_20_c5 ∧ E08_20_c6

theorem E08_20_holds : E08_20 := by
  unfold E08_20
  exact ⟨(by unfold E08_20_c1; exact @Lex.Majority.panelErr_eq), (by unfold E08_20_c2; exact @Lex.Majority.lot_panel_lt), (by unfold E08_20_c3; exact @Lex.TradeII.lot_beats_party), (by unfold E08_20_c4; exact @Lex.Majority.lot_panel_of_badMinority), (by unfold E08_20_c5; exact @Lex.TradeII.standing_tribunal_superior), (by unfold E08_20_c6; exact @Lex.Treaties.tribunal_superior)⟩

open scoped Classical in

def E08_21_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W),
    C.EqualBadChance →
      ∀ (x y : W.Being),
        W.actor x →
          W.actor y →
            ∀ (lx ly : C.Law) (g H : ℝ),
              (∀ (s : C.State) (b : W.Being), C.welfare lx s b = if C.bad s x then g - H else g) →
                (∀ (s : C.State) (b : W.Being), C.welfare ly s b = if C.bad s y then g - H else g) →
                  ∀ (T : ℕ) (φ : ℝ → ℝ), C.value T φ lx = C.value T φ ly

open scoped Classical in

def E08_21_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x : W.Being),
    W.actor x →
      ∀ (lK lCap : C.Law) (g H c : ℝ),
        (∀ (s : C.State) (b : W.Being), C.welfare lK s b = if C.bad s x then g - H else g) →
          (∀ (s : C.State) (b : W.Being), C.welfare lCap s b = g - c) →
            c * C.mass < C.pBad x * H → C.Superior lCap lK

open scoped Classical in

def E08_21_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x : W.Being),
    W.actor x →
      ∀ (lK lCap : C.Law) (g H c : ℝ),
        (∀ (s : C.State) (b : W.Being), C.welfare lK s b = if C.bad s x then g - H else g) →
          (∀ (s : C.State) (b : W.Being), C.welfare lCap s b = g - c) →
            c * C.mass < C.pBad x * H → lCap ∈ C.feasible → ¬C.Justified lK

def E08_21_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lFree lX : C.Law) (v : ℝ), (∀ (s : C.State) (b : W.Being), C.welfare lFree s b = v) → (∀ (s : C.State) (b : W.Being), C.welfare lX s b ≤ v) → (∃ s b, C.welfare lX s b < v) → lFree ∈ C.feasible → ¬C.Justified lX

open scoped Classical in

def E08_21_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x : W.Being),
    W.actor x →
      ∀ (lK lCap : C.Law) (g H c : ℝ),
        (∀ (s : C.State) (b : W.Being), C.welfare lK s b = if C.bad s x then g - H else g) →
          (∀ (s : C.State) (b : W.Being), C.welfare lCap s b = g - c) →
            c * C.mass < C.pBad x * H → C.Superior lCap lK

def E08_21 : Prop :=
  E08_21_c1 ∧ E08_21_c2 ∧ E08_21_c3 ∧ E08_21_c4 ∧ E08_21_c5

theorem E08_21_holds : E08_21 := by
  unfold E08_21
  exact ⟨(by unfold E08_21_c1; exact @Lex.AIGovernance.export_mirror), (by unfold E08_21_c2; exact @Lex.AIGovernance.export_capability_superior), (by unfold E08_21_c3; exact @Lex.AIGovernance.export_rule_not_justified), (by unfold E08_21_c4; exact @Lex.AIGovernance.export_ordinary_rejected), (by unfold E08_21_c5; exact @Lex.Bottlenecks.capability_rule_superior)⟩

def E08_22_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (inst : DecidableEq W.Being) (K O : Finset W.Being), Disjoint K O → K.Nonempty → O.Nonempty → ∀ (lc lt : C.Law) (w0 x R : ℝ), 0 < R → (∀ b ∈ K ∪ O, C.chance b = w0) → (∀ (s : C.State), ∀ b ∈ K, C.welfare lc s b = x + R / ↑K.card) → (∀ (s : C.State), ∀ b ∈ O, C.welfare lc s b = x) → (∀ (s : C.State), ∀ b ∈ K ∪ O, C.welfare lt s b = x + R / ↑(K ∪ O).card) → (∀ (s : C.State), ∀ b ∉ K ∪ O, C.welfare lc s b = C.welfare lt s b) → C.Superior lt lc

def E08_22_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (inst : DecidableEq W.Being) (K O : Finset W.Being), Disjoint K O → K.Nonempty → O.Nonempty → ∀ (lc lt : C.Law) (w0 x R : ℝ), 0 < R → (∀ b ∈ K ∪ O, C.chance b = w0) → (∀ (s : C.State), ∀ b ∈ K, C.welfare lc s b = x + R / ↑K.card) → (∀ (s : C.State), ∀ b ∈ O, C.welfare lc s b = x) → (∀ (s : C.State), ∀ b ∈ K ∪ O, C.welfare lt s b = x + R / ↑(K ∪ O).card) → (∀ (s : C.State), ∀ b ∉ K ∪ O, C.welfare lc s b = C.welfare lt s b) → lt ∈ C.feasible → ¬C.Justified lc

def E08_22_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (inst : DecidableEq W.Being) (P L : Finset W.Being), Disjoint P L → P.Nonempty → L.Nonempty → ∀ (lp lt : C.Law) (w0 x R : ℝ), 0 < R → (∀ b ∈ P ∪ L, C.chance b = w0) → (∀ (s : C.State), ∀ b ∈ P, C.welfare lp s b = x + R / ↑P.card) → (∀ (s : C.State), ∀ b ∈ L, C.welfare lp s b = x) → (∀ (s : C.State), ∀ b ∈ P ∪ L, C.welfare lt s b = x + R / ↑(P ∪ L).card) → (∀ (s : C.State), ∀ b ∉ P ∪ L, C.welfare lp s b = C.welfare lt s b) → C.Superior lt lp

def E08_22 : Prop :=
  E08_22_c1 ∧ E08_22_c2 ∧ E08_22_c3

theorem E08_22_holds : E08_22 := by
  unfold E08_22
  exact ⟨(by unfold E08_22_c1; exact @Lex.GlobalGoods.coastal_rent_in_trust), (by unfold E08_22_c2; exact @Lex.GlobalGoods.coastal_not_justified), (by unfold E08_22_c3; exact @Lex.Contract.superior_of_trust)⟩

def E08_23_c1 : Prop :=
  ∀ (p c E E' : ℝ) (Y : ℝ → ℝ), p * Y E = c * E → 0 < p * Y E' - c * E' → p * Y E - c * E = 0 ∧ p * Y E - c * E < p * Y E' - c * E'

def E08_23_c2 : Prop :=
  ∀ (p c Es : ℝ) (Y : ℝ → ℝ), 0 < Es → p * Y Es = (c + (p * Y Es - c * Es) / Es) * Es ∧ (p * Y Es - c * Es) / Es * Es = p * Y Es - c * Es

def E08_23_c3 : Prop :=
  ∀ (p c τ E Es : ℝ) (Y : ℝ → ℝ), StrictAntiOn (β := ℝ) (fun E => p * Y E / E) (Set.Ioi 0) → 0 < E → 0 < Es → p * Y E / E = c + τ → p * Y Es / Es = c + τ → E = Es

def E08_23 : Prop :=
  E08_23_c1 ∧ E08_23_c2 ∧ E08_23_c3

theorem E08_23_holds : E08_23 := by
  unfold E08_23
  exact ⟨(by unfold E08_23_c1; exact @Lex.GlobalGoods.open_access_dissipates), (by unfold E08_23_c2; exact @Lex.GlobalGoods.charge_restores), (by unfold E08_23_c3; exact @Lex.GlobalGoods.charge_unique)⟩

def E08_24_c1 : Prop :=
  ∀ (p c Es : ℝ) (Y : ℝ → ℝ), 0 < Es → p * Y Es = (c + (p * Y Es - c * Es) / Es) * Es ∧ (p * Y Es - c * Es) / Es * Es = p * Y Es - c * Es

def E08_24_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (inst : DecidableEq W.Being) (K O : Finset W.Being), Disjoint K O → K.Nonempty → O.Nonempty → ∀ (lc lt : C.Law) (w0 x R : ℝ), 0 < R → (∀ b ∈ K ∪ O, C.chance b = w0) → (∀ (s : C.State), ∀ b ∈ K, C.welfare lc s b = x + R / ↑K.card) → (∀ (s : C.State), ∀ b ∈ O, C.welfare lc s b = x) → (∀ (s : C.State), ∀ b ∈ K ∪ O, C.welfare lt s b = x + R / ↑(K ∪ O).card) → (∀ (s : C.State), ∀ b ∉ K ∪ O, C.welfare lc s b = C.welfare lt s b) → C.Superior lt lc

def E08_24 : Prop :=
  E08_24_c1 ∧ E08_24_c2

theorem E08_24_holds : E08_24 := by
  unfold E08_24
  exact ⟨(by unfold E08_24_c1; exact @Lex.GlobalGoods.charge_restores), (by unfold E08_24_c2; exact @Lex.GlobalGoods.coastal_rent_in_trust)⟩

def E08_25_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lC lO : C.Law) (K : Finset W.Being) (v : ℝ), Lex.GlobalGoods.NonRival C lC lO K v → (∃ b, b ∉ K) → ∀ (_inst : Nonempty C.State), C.ParetoBetter lO lC

def E08_25_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lC lO : C.Law) (K : Finset W.Being) (v : ℝ), Lex.GlobalGoods.NonRival C lC lO K v → (∃ b, b ∉ K) → ∀ (_inst : Nonempty C.State), lO ∈ C.feasible → ¬C.Justified lC

def E08_25_c3 : Prop :=
  Lex.GlobalGoods.Models.cPR.Superior Lex.GlobalGoods.Models.LP.claims Lex.GlobalGoods.Models.LP.open_ ∧ Lex.GlobalGoods.Models.cPR.Justified Lex.GlobalGoods.Models.LP.claims ∧ ¬Lex.GlobalGoods.Models.cPR.Justified Lex.GlobalGoods.Models.LP.open_ ∧ Lex.BadMinority Lex.GlobalGoods.Models.cPR

def E08_25 : Prop :=
  E08_25_c1 ∧ E08_25_c2 ∧ E08_25_c3

theorem E08_25_holds : E08_25 := by
  unfold E08_25
  exact ⟨(by unfold E08_25_c1; exact @Lex.GlobalGoods.NonRival.paretoBetter), (by unfold E08_25_c2; exact @Lex.GlobalGoods.NonRival.not_justified), (by unfold E08_25_c3; exact @Lex.GlobalGoods.Models.rival_results)⟩

def E08_26_c1 : Prop :=
  ∀ (q k : ℕ) (α d : ℝ), q ≤ k → α < 1 → Lex.PublicDebt.holdPay q k Bool.true α d < Lex.PublicDebt.holdPay q k Bool.false α d

def E08_26_c2 : Prop :=
  ∀ (n k : ℕ) (α : ℝ), k < n → α < 1 → ↑n * α < ↑k * α + HSub.hSub (α := ℝ) ↑n ↑k * 1

def E08_26_c3 : Prop :=
  ∀ (q k : ℕ) (α d : ℝ), d ≤ α → ∀ (accepts : Bool), Lex.PublicDebt.cacPay q k accepts α d ≤ Lex.PublicDebt.cacPay q k Bool.true α d

def E08_26_c4 : Prop :=
  ∀ (n q : ℕ) (α d : ℝ), 1 ≤ n → q ≤ n → Lex.PublicDebt.cacPay q (n - 1) Bool.true α d = α

def E08_26_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Cr H : Finset W.Being) (lN lC : C.Law) (d α x : ℝ) (distress : C.State → Prop), Lex.PublicDebt.Restructure C Cr H lN lC d α x distress → ∀ (s₀ : C.State), distress s₀ → d < α ∧ Cr.Nonempty ∨ 0 < x ∧ H.Nonempty → lC ∈ C.feasible → C.Superior lC lN ∧ ¬C.Justified lN

def E08_26_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lR lS : C.Law) (m : C.State → ℝ) (w0 : ℝ), Lex.Insolvency.Race C G lR lS m w0 → (∃ s, ∃ b ∈ G, C.welfare lR s b < m s) → lS ∈ C.feasible → ¬C.Justified lR

def E08_26_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lR lS : C.Law) (m : C.State → ℝ) (w0 : ℝ), Lex.Insolvency.Race C G lR lS m w0 → (∃ s, ∃ b ∈ G, C.welfare lR s b < m s) → lS ∈ C.feasible → ¬C.Justified lR

def E08_26 : Prop :=
  E08_26_c1 ∧ E08_26_c2 ∧ E08_26_c3 ∧ E08_26_c4 ∧ E08_26_c5 ∧ E08_26_c6 ∧ E08_26_c7

theorem E08_26_holds : E08_26 := by
  unfold E08_26
  exact ⟨(by unfold E08_26_c1; exact @Lex.PublicDebt.holdout_gain), (by unfold E08_26_c2; exact @Lex.PublicDebt.holdouts_cost_more), (by unfold E08_26_c3; exact @Lex.PublicDebt.cac_accept_dominant), (by unfold E08_26_c4; exact @Lex.PublicDebt.cac_all_accept), (by unfold E08_26_c5; exact @Lex.PublicDebt.cac_superior), (by unfold E08_26_c6; exact @Lex.PublicDebt.sovereign_stay), (by unfold E08_26_c7; exact @Lex.Insolvency.Race.not_justified)⟩

def E08_27_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (L F : Finset W.Being) (lR lE : C.Law) (μ h : ℝ), C.Shift L F lR lE μ h → lR ∈ C.feasible → ∀ (m : ℝ), (∀ (s : C.State), ∀ b ∈ L, m ≤ C.welfare lR s b) → (∀ (s : C.State), ∀ b ∈ F, C.welfare lR s b ≤ m) → Lex.PublicDebt.Repays C L F μ h → 0 < h → F.Nonempty → C.Superior lR lE ∧ ¬C.Justified lE

def E08_27_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (k : W.Being) (lendA refuse : C.Action), W.actor k → C.selfish s k → C.payoffIf l s k lendA < C.payoffIf l s k refuse → C.act l s k ≠ lendA

def E08_27_c3 : Prop :=
  Lex.PublicDebt.Models.cOD.Shift Lex.PublicDebt.Models.Lender Lex.PublicDebt.Models.Next Bool.false Bool.true 1 3 ∧ Lex.PublicDebt.Models.cOD.Superior Bool.false Bool.true ∧ ¬Lex.PublicDebt.Models.cOD.Justified Bool.true ∧ Lex.BadMinority Lex.PublicDebt.Models.cOD

def E08_27_c4 : Prop :=
  Lex.PublicDebt.Models.cOD2.Shift Lex.PublicDebt.Models.Lender Lex.PublicDebt.Models.Next Bool.false Bool.true 1 3 ∧ Lex.PublicDebt.Models.cOD2.Justified Bool.true ∧ Lex.BadMinority Lex.PublicDebt.Models.cOD2

def E08_27 : Prop :=
  E08_27_c1 ∧ E08_27_c2 ∧ E08_27_c3 ∧ E08_27_c4

theorem E08_27_holds : E08_27 := by
  unfold E08_27
  exact ⟨(by unfold E08_27_c1; exact @Lex.PublicDebt.odious_debt_not_enforced), (by unfold E08_27_c2; exact @Lex.PublicDebt.selfish_lender_refuses), (by unfold E08_27_c3; exact @Lex.PublicDebt.Models.odious_model), (by unfold E08_27_c4; exact @Lex.PublicDebt.Models.odious_separation_needed)⟩

def E08_28_c1 : Prop :=
  ∀ (ι : Type) (inst : Fintype ι) (inst_1 : Nonempty ι) (x : ι → ℝ) (i : ι), (∀ (j : ι), 0 ≤ x j) → x i = 0 → Lex.Aggregate.weakest x = 0

def E08_28_c2 : Prop :=
  ∀ (ι : Type) [inst : Fintype ι] [inst_1 : Nonempty ι] [inst_2 : DecidableEq ι] (v L : ι → ℝ) (i : ι),
    v i < L i →
      (v i * Lex.Aggregate.weakest fun (x : ι) => 1) - L i * 1 <
        v i * Lex.Aggregate.weakest (Function.update (fun (x : ι) => 1) i 0) - L i * 0

def E08_28_c3 : Prop :=
  ∀ (ι : Type) [inst : Fintype ι] [Nonempty ι] (v L : ι → ℝ),
    0 ≤ ∑ i : ι, (v i - L i) → ∃ (t : ι → ℝ), ∑ i : ι, t i = 0 ∧ ∀ (i : ι), 0 ≤ v i - L i + t i

def E08_28_c4 : Prop :=
  ∀ (ι : Type) (inst : Fintype ι) (v L t : ι → ℝ), ∑ i : ι, t i = 0 → (∀ (i : ι), 0 ≤ v i - L i + t i) → 0 ≤ ∑ i : ι, (v i - L i)

def E08_28_c5 : Prop :=
  ∀ (ι : Type) [inst : Fintype ι] [inst_1 : Nonempty ι] (x : ι → ℝ) (i : ι),
    (∀ (j : ι), x j ≤ x i) → Lex.Aggregate.bestShot x = x i

def E08_28_c6 : Prop :=
  ∀ (ι : Type) (U S : Finset ι), S ⊆ U → ∀ (f : ι → ℝ), ∑ i ∈ S, f i ≤ ∑ i ∈ U with 0 ≤ f i, f i

def E08_28 : Prop :=
  E08_28_c1 ∧ E08_28_c2 ∧ E08_28_c3 ∧ E08_28_c4 ∧ E08_28_c5 ∧ E08_28_c6

theorem E08_28_holds : E08_28 := by
  unfold E08_28
  exact ⟨(by unfold E08_28_c1; exact @Lex.Health.one_defector), (by unfold E08_28_c2; exact @Lex.Health.defects), (by unfold E08_28_c3; exact @Lex.Health.reporting_compensable), (by unfold E08_28_c4; exact @Lex.Health.compensable_needs_surplus), (by unfold E08_28_c5; exact @Lex.Health.bestShot_one_suffices), (by unfold E08_28_c6; exact @Lex.threshold_optimal)⟩

def E08_29_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (e : W.Being) (lD lG : C.Law) (d gv cv : W.Being → ℝ), C.Captured e lD lG d gv cv → W.actor e → (∀ (b : W.Being), gv b ≤ d b) → (∀ (b : W.Being), cv b ≤ d b) → (∃ b, cv b < d b) → C.ParetoBetter lD lG

def E08_29_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (e : W.Being) (lD lG : C.Law) (d gv cv : W.Being → ℝ), C.Captured e lD lG d gv cv → (∀ (b : W.Being), ∑ s ∈ C.states, C.prob s * C.welfare lG s b ≤ C.mass * d b) → (∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lG s b < C.mass * d b) → C.Superior lD lG

def E08_29_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lu le : C.Law), (∀ (s : C.State), ∀ b ∈ G, C.welfare le s b = Lex.MarketFailures.mean C G lu s) → (∀ (s : C.State), ∀ b ∉ G, C.welfare le s b = C.welfare lu s b) → (∃ s, ∃ b ∈ G, C.welfare lu s b ≠ Lex.MarketFailures.mean C G lu s) → C.Superior le lu

def E08_29 : Prop :=
  E08_29_c1 ∧ E08_29_c2 ∧ E08_29_c3

theorem E08_29_holds : E08_29 := by
  unfold E08_29
  exact ⟨(by unfold E08_29_c1; exact @Lex.GlobalGoods.direct_paretoBetter), (by unfold E08_29_c2; exact @Lex.GlobalGoods.direct_superior), (by unfold E08_29_c3; exact @Lex.GlobalGoods.global_equalize_superior)⟩

def E08_30_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law), C.Justified l → l' ∈ C.feasible → ∀ (b : W.Being), (∀ (s : C.State), C.welfare l s b ≤ C.welfare l' s b) → (∃ s, C.welfare l s b < C.welfare l' s b) → ∃ s c, c ≠ b ∧ C.welfare l' s c < C.welfare l s c

def E08_30_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : Lex.Liberties C) (l : C.Law) (b : W.Being) (x : W.Liberty), ¬C.free l b x → L.lift l b x ∈ C.feasible → (∀ (s : C.State) (c : W.Being), c ≠ b → C.welfare l s c ≤ C.welfare (L.lift l b x) s c) → (∀ (s : C.State), ¬L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b) → (∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) → ¬C.ExAnteFreedom L.competent L.lift l

open scoped Classical in

def E08_30_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (b : W.Being) (T : ℕ) (gain : ℝ) (loss : W.Being → ℝ),
    (∀ c ∈ (W.upto T).erase b, C.chance c = C.chance b) →
      (C.chance b * gain ≤ ∑ c ∈ (W.upto T).erase b, C.chance c * loss c ↔ gain ≤ ∑ c ∈ (W.upto T).erase b, loss c)

open scoped Classical in

def E08_30_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W),
    C.EqualBadChance →
      ∀ (m r : W.Being),
        W.actor m →
          W.actor r →
            ∀ (A B : ℝ),
              (∑ s ∈ C.states, C.prob s * if C.bad s m then A else B) =
                ∑ s ∈ C.states, C.prob s * if C.bad s r then A else B

open scoped Classical in

def E08_30_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being),
    (∀ (s : C.State), C.welfare l s b ≤ C.welfare l' s b) →
      ∀ (T : ℕ),
        W.gen b ≤ T →
          (C.valueP T id (C.judged compt l l' b) < C.value T id l ↔
            C.chance b * (C.expWelfare l' b - C.expWelfare l b) <
              ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c))

open scoped Classical in

def E08_30_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (t : ℝ),
    (∃ l' ∈ C.cascadeSuffering, C.WeighedFreedomStrict I.competent I.lift l') →
      ∀ l ∈ C.Cascade I t,
        ∀ (b : W.Being) (x : W.Liberty),
          ¬C.free l b x →
            I.lift l b x ∈ C.feasible →
              (∀ (s : C.State), C.welfare l s b ≤ C.welfare (I.lift l b x) s b) →
                ∀ᶠ (T : ℕ) in Filter.atTop,
                  C.chance b * (C.expWelfare (I.lift l b x) b - C.expWelfare l b) <
                    ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare (I.lift l b x) c)

def E08_30 : Prop :=
  E08_30_c1 ∧ E08_30_c2 ∧ E08_30_c3 ∧ E08_30_c4 ∧ E08_30_c5 ∧ E08_30_c6

theorem E08_30_holds : E08_30 := by
  unfold E08_30
  exact ⟨(by unfold E08_30_c1; exact @Lex.International.Justified.restriction_protects), (by unfold E08_30_c2; exact @Lex.International.restriction_rejected), (by unfold E08_30_c3; exact @Lex.International.migration_persons), (by unfold E08_30_c4; exact @Lex.International.mover_risk_same), (by unfold E08_30_c5; exact @Lex.International.migration_passes_strict_iff), (by unfold E08_30_c6; exact @Lex.International.cascade_movement_strict)⟩

def E08_31_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (V : Lex.Levels C) (l : C.Law), C.SubsidiaryCapable V.move V.can l → ∀ (t : C.Task) (G : Set W.Being), G ⊆ C.affected t → G ⊆ C.scope (C.assigned l t)

def E08_31_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop) (l : C.Law), C.Justified l → Lex.Subsidiarity.Reassign C move can → Lex.Subsidiarity.DevolutionC C move can → Lex.Subsidiarity.UnableC C move can → C.SubsidiaryCapable move can l

open scoped Classical in

def E08_31_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being),
    (∀ (s : C.State), C.welfare l s b ≤ C.welfare l' s b) →
      ∀ (T : ℕ),
        W.gen b ≤ T →
          (C.valueP T id (C.judged compt l l' b) < C.value T id l ↔
            C.chance b * (C.expWelfare l' b - C.expWelfare l b) <
              ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c))

def E08_31 : Prop :=
  E08_31_c1 ∧ E08_31_c2 ∧ E08_31_c3

theorem E08_31_holds : E08_31 := by
  unfold E08_31
  exact ⟨(by unfold E08_31_c1; exact @Lex.International.planetary_of_global_v2), (by unfold E08_31_c2; exact @Lex.Subsidiarity.Justified.subsidiaryCapable), (by unfold E08_31_c3; exact @Lex.International.migration_passes_strict_iff)⟩

def E08_32_c1 : Prop :=
  ∀ (ι : Type) (N S : Finset ι), S ⊆ N → ∀ (v e : ι → ℝ), Lex.Immigration.admitSurplus S v e ≤ Lex.Immigration.chargeSurplus N v e

def E08_32_c2 : Prop :=
  ∀ (ι : Type) (N : Finset ι) (v e : ι → ℝ), Lex.Immigration.admitSurplus ({i ∈ N | e i < v i}) v e = Lex.Immigration.chargeSurplus N v e

def E08_32_c3 : Prop :=
  ∀ (ι : Type) (N S : Finset ι), S ⊆ N → ∀ (v e : ι → ℝ) (i : ι), i ∈ N → i ∉ S → e i < v i → Lex.Immigration.admitSurplus S v e < Lex.Immigration.chargeSurplus N v e

def E08_32_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (ι : Type) (G : Finset W.Being) (k0 : C.State → ℝ) (lQ lC : C.Law) (N S : Finset ι) (v e : ι → ℝ) (lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lC ∈ C.feasible → C.Surplus G k0 lQ (Lex.Immigration.admitSurplus S v e) → C.Surplus G k0 lC (Lex.Immigration.chargeSurplus N v e) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lQ s b ≤ C.welfare lC s b) → (∀ (s : C.State), C.lossOf G lQ lC s ≤ M) → Max.max (lam - 1) 0 * M < Lex.Immigration.chargeSurplus N v e - Lex.Immigration.admitSurplus S v e → ¬C.Justified lQ

def E08_32_c5 : Prop :=
  (Lex.Immigration.chargeSurplus Finset.univ ![3, 1, 2] fun x => 2) = 1 ∧
    (Lex.Immigration.admitSurplus {1, 2} ![3, 1, 2] fun x => 2) = -1

def E08_32 : Prop :=
  E08_32_c1 ∧ E08_32_c2 ∧ E08_32_c3 ∧ E08_32_c4 ∧ E08_32_c5

theorem E08_32_holds : E08_32 := by
  unfold E08_32
  exact ⟨(by unfold E08_32_c1; exact @Lex.Immigration.admit_le_charge), (by unfold E08_32_c2; exact @Lex.Immigration.charge_attains), (by unfold E08_32_c3; exact @Lex.Immigration.admit_lt_charge_of_excluded), (by unfold E08_32_c4; exact @Lex.Migrate.ImmigrationW.quota_not_justified_W), (by unfold E08_32_c5; exact @Lex.Immigration.Models.charge_example)⟩

def E08_33_c1 : Prop :=
  ∀ (V w T t : ℝ), Lex.Space.NoPreempt V (fun x => w * (T - x)) t → V - w * (T - t) ≤ 0

def E08_33_c2 : Prop :=
  ∀ (V : ℝ) (c : ℝ → ℝ) (t : ℝ), ContinuousWithinAt c (Set.Iio t) t → Lex.Space.NoPreempt V c t → V - c t ≤ 0

def E08_33_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lq : C.Law) (base : W.Being → ℝ) (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ), Lex.Space.Race C G lq base V c win t e → ∀ (la : C.Law), la ∈ C.feasible → (∀ (s : C.State), ∀ b ∈ G, base b < C.welfare la s b) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lq s b ≤ C.welfare la s b) → ¬C.Justified lq

def E08_33_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ)
    (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ),
    Lex.Space.Race C G lr base V c win t e →
      ∀ la ∈ C.feasible,
        (∀ (s : C.State), ∀ b ∈ G, base b < C.welfare la s b) →
          (∀ (s : C.State), ∀ b ∉ G, C.welfare lr s b ≤ C.welfare la s b) → ¬C.Justified lr

def E08_33 : Prop :=
  E08_33_c1 ∧ E08_33_c2 ∧ E08_33_c3 ∧ E08_33_c4

theorem E08_33_holds : E08_33 := by
  unfold E08_33
  exact ⟨(by unfold E08_33_c1; exact @Lex.Immigration.queue_dissipates), (by unfold E08_33_c2; exact @Lex.Space.race_dissipates), (by unfold E08_33_c3; exact @Lex.Immigration.queue_not_justified), (by unfold E08_33_c4; exact @Lex.Space.Race.not_justified)⟩

def E08_34_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (ι : Type) (G : Finset W.Being) (k0 : C.State → ℝ) (lF lC : C.Law) (N : Finset ι) (v e : ι → ℝ) (lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lC ∈ C.feasible → C.Surplus G k0 lF (Lex.Immigration.admitSurplus N v e) → C.Surplus G k0 lC (Lex.Immigration.chargeSurplus N v e) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lF s b ≤ C.welfare lC s b) → (∀ (s : C.State), C.lossOf G lF lC s ≤ M) → Max.max (lam - 1) 0 * M < Lex.Immigration.chargeSurplus N v e - Lex.Immigration.admitSurplus N v e → ¬C.Justified lF

def E08_34_c2 : Prop :=
  ∀ (ι : Type) (N S : Finset ι),
    S ⊆ N →
      ∀ (v e : ι → ℝ), ∀ i ∈ S, v i < e i → Lex.Immigration.admitSurplus S v e < Lex.Immigration.chargeSurplus N v e

def E08_34_c3 : Prop :=
  ∀ (ι : Type) (N : Finset ι) (v e : ι → ℝ),
    (∀ i ∈ N, e i ≤ 0) →
      (∀ i ∈ N, 0 ≤ v i) → Lex.Immigration.chargeSurplus N v e = Lex.Immigration.admitSurplus N v e

def E08_34 : Prop :=
  E08_34_c1 ∧ E08_34_c2 ∧ E08_34_c3

theorem E08_34_holds : E08_34 := by
  unfold E08_34
  exact ⟨(by unfold E08_34_c1; exact @Lex.Migrate.ImmigrationW.free_entry_not_justified_W), (by unfold E08_34_c2; exact @Lex.Immigration.admit_lt_charge_of_admitted), (by unfold E08_34_c3; exact @Lex.Immigration.charge_free)⟩

def E08_35_c1 : Prop :=
  ∀ (A v c : ℝ), A < c → c < v → ¬Lex.Immigration.EntersUpfront A v c ∧ Lex.Immigration.EntersDeferred v c

def E08_35_c2 : Prop :=
  ∀ (A v c : ℝ), Lex.Immigration.EntersUpfront A v c → Lex.Immigration.EntersDeferred v c

def E08_35 : Prop :=
  E08_35_c1 ∧ E08_35_c2

theorem E08_35_holds : E08_35 := by
  unfold E08_35
  exact ⟨(by unfold E08_35_c1; exact @Lex.Immigration.upfront_excludes_poor), (by unfold E08_35_c2; exact @Lex.Immigration.deferred_of_upfront)⟩

def E08_36_c1 : Prop :=
  ∀ (m₁ m₂ wr wage : ℝ), m₁ ≤ wage → wage ≤ m₂ → m₁ - wr ≤ wage - wr ∧ 0 ≤ m₂ - wage ∧ wage - wr + (m₂ - wage) - (m₁ - wr) = m₂ - m₁

def E08_36_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (o a : W.Being) (lT lP : C.Law), o ≠ a → C.chance o = C.chance a → lP ∈ C.feasible → (∀ (s : C.State), C.welfare lT s a ≤ C.welfare lP s o ∧ C.welfare lT s a ≤ C.welfare lP s a) → (∀ (s : C.State), C.welfare lT s o + C.welfare lT s a ≤ C.welfare lP s o + C.welfare lP s a) → (∀ (s : C.State) (b : W.Being), b ≠ o → b ≠ a → C.welfare lT s b ≤ C.welfare lP s b) → (∃ s, C.welfare lT s o + C.welfare lT s a < C.welfare lP s o + C.welfare lP s a) → ¬C.Justified lT

def E08_36_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (o a : W.Being) (lU lP : C.Law), o ≠ a → C.chance o = C.chance a → (∀ (s : C.State), C.welfare lU s a ≤ C.welfare lP s o ∧ C.welfare lU s a ≤ C.welfare lP s a) → (∀ (s : C.State), C.welfare lU s o + C.welfare lU s a ≤ C.welfare lP s o + C.welfare lP s a) → (∀ (s : C.State) (b : W.Being), b ≠ o → b ≠ a → C.welfare lU s b ≤ C.welfare lP s b) → (∃ s, C.welfare lU s o + C.welfare lU s a < C.welfare lP s o + C.welfare lP s a) → C.Superior lP lU

def E08_36_c4 : Prop :=
  ∀ (a b p LM LC : ℝ), 0 < b → a < p → 2 * b * LM = p - a → b * LC = p - a → (∀ (L : ℝ), (p - (a + b * L)) * L ≤ (p - (a + b * LM)) * LM) ∧ (∀ (L : ℝ), (p - a) * L - b * L ^ 2 / 2 ≤ (p - a) * LC - b * LC ^ 2 / 2) ∧ LM < LC ∧ a + b * LM < p ∧ (p - a) * LC - b * LC ^ 2 / 2 - ((p - a) * LM - b * LM ^ 2 / 2) = (p - a) ^ 2 / (8 * b) ∧ 0 < (p - a) ^ 2 / (8 * b)

def E08_36_c5 : Prop :=
  Lex.BadMinority (Lex.ThreeActors.Tax3.econU3 Bool Set.univ Lex.Immigration.Models.wTied) ∧ ¬(Lex.ThreeActors.Tax3.econU3 Bool Set.univ Lex.Immigration.Models.wTied).Justified Bool.false

def E08_36 : Prop :=
  E08_36_c1 ∧ E08_36_c2 ∧ E08_36_c3 ∧ E08_36_c4 ∧ E08_36_c5

theorem E08_36_holds : E08_36 := by
  unfold E08_36
  exact ⟨(by unfold E08_36_c1; exact @Lex.Immigration.tied_weighing), (by unfold E08_36_c2; exact @Lex.Immigration.tied_not_justified), (by unfold E08_36_c3; exact @Lex.Employment.paid_superior), (by unfold E08_36_c4; exact @Lex.Employment.monopsony), (by unfold E08_36_c5; exact @Lex.Immigration.Models.tied_model)⟩

def E08_37_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lS lR : C.Law), lS ∈ C.feasible → C.act lS = C.act lR → (∀ (s : C.State) (b : W.Being), L.burden lS s b ≤ L.burden lR s b) → (∀ (s : C.State) (b : W.Being), L.receipt lR s b ≤ L.receipt lS s b) → (∃ s b, L.burden lS s b < L.burden lR s b) → ¬C.Justified lR

def E08_37_c2 : Prop :=
  ∀ (ρ H g : ℝ), 0 < g → Lex.Immigration.removalValue 0 ρ H g < 0

def E08_37_c3 : Prop :=
  ∀ (δ ρ H g : ℝ), 0 < Lex.Immigration.removalValue δ ρ H g ↔ g < δ * ρ * H

open scoped Classical in

def E08_37_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W),
    C.EqualBadChance →
      ∀ (m r : W.Being),
        W.actor m →
          W.actor r →
            ∀ (A B : ℝ),
              (∑ s ∈ C.states, C.prob s * if C.bad s m then A else B) =
                ∑ s ∈ C.states, C.prob s * if C.bad s r then A else B

def E08_37 : Prop :=
  E08_37_c1 ∧ E08_37_c2 ∧ E08_37_c3 ∧ E08_37_c4

theorem E08_37_holds : E08_37 := by
  unfold E08_37
  exact ⟨(by unfold E08_37_c1; exact @Lex.Immigration.crimmigration_not_justified), (by unfold E08_37_c2; exact @Lex.Immigration.removal_displaces), (by unfold E08_37_c3; exact @Lex.Immigration.removal_value_pos_iff), (by unfold E08_37_c4; exact @Lex.International.mover_risk_same)⟩

def E08_38_c1 : Prop :=
  ∀ (π H k : ℝ), 0 < H → (0 < Lex.Immigration.grantGain π H k ↔ k / H < π)

def E08_38_c2 : Prop :=
  ∀ (H k : ℝ), 0 < H → 2 * k < H → k / H < 1 / 2

def E08_38_c3 : Prop :=
  ∀ (H H' k : ℝ), 0 < H → H ≤ H' → 0 ≤ k → k / H' ≤ k / H

def E08_38_c4 : Prop :=
  ∀ (π H k : ℝ), 0 < H → k / H < π → π ≤ 1 / 2 → 0 < Lex.Immigration.grantGain π H k ∧ ¬1 / 2 < π

def E08_38_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (E E' : ℝ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = E * case b ∧ Lex.Courts.mass C R.wrong' b = E' * case b) → E' ≤ E → R.burden < (E - E') * R.stake case → C.Superior l' l

def E08_38 : Prop :=
  E08_38_c1 ∧ E08_38_c2 ∧ E08_38_c3 ∧ E08_38_c4 ∧ E08_38_c5

theorem E08_38_holds : E08_38 := by
  unfold E08_38
  exact ⟨(by unfold E08_38_c1; exact @Lex.Immigration.grant_iff), (by unfold E08_38_c2; exact @Lex.Immigration.grantThr_lt_half), (by unfold E08_38_c3; exact @Lex.Immigration.grantThr_anti), (by unfold E08_38_c4; exact @Lex.Immigration.balance_refuses), (by unfold E08_38_c5; exact @Lex.Immigration.asylum_standard_superior)⟩

def E08_39_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lF lK : C.Law) (b : W.Being), Lex.PersonalRights.ConductSuffices C lF lK b → lK ∈ C.feasible → ¬C.Justified lF

def E08_39_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lF lK : C.Law) (b : W.Being), Lex.PersonalRights.ConductSuffices C lF lK b → lK ∈ C.feasible → ¬C.Justified lF

def E08_39_c3 : Prop :=
  ∀ (θ t : ℝ), (∀ (π : ℝ), t < π → θ < π) ↔ θ ≤ t

open scoped Classical in

def E08_39_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W),
    C.EqualBadChance →
      ∀ (m r : W.Being),
        W.actor m →
          W.actor r →
            ∀ (A B : ℝ),
              (∑ s ∈ C.states, C.prob s * if C.bad s m then A else B) =
                ∑ s ∈ C.states, C.prob s * if C.bad s r then A else B

def E08_39 : Prop :=
  E08_39_c1 ∧ E08_39_c2 ∧ E08_39_c3 ∧ E08_39_c4

theorem E08_39_holds : E08_39 := by
  unfold E08_39
  exact ⟨(by unfold E08_39_c1; exact @Lex.HumanRights.exclusion_by_status_rejected), (by unfold E08_39_c2; exact @Lex.PersonalRights.forfeiture_rejected), (by unfold E08_39_c3; exact @Lex.Immigration.screen_safe_iff), (by unfold E08_39_c4; exact @Lex.International.mover_risk_same)⟩

def E08_40_c1 : Prop :=
  ∀ (e₀ e₁ L h : ℝ), Lex.Courts.mathewsLoss e₁ L h < Lex.Courts.mathewsLoss e₀ L 0 ↔ h < (e₀ - e₁) * L

def E08_40_c2 : Prop :=
  ∀ (e₀ e₁ g π H h : ℝ), e₁ ≤ e₀ → 0 ≤ π → 0 ≤ H → h < (e₀ - e₁) * g → h < (e₀ - e₁) * (g + π * H)

def E08_40_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ e₁ : ℝ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = e₀ * case b ∧ Lex.Courts.mass C R.wrong' b = e₁ * case b) → e₁ ≤ e₀ → R.burden < (e₀ - e₁) * R.stake case → C.Superior l' l

def E08_40_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), C.feasible = {l, l'} → R.Progressive → 0 < R.gain → R.gain < R.burden → C.Justified l ∧ C.Justified l'

def E08_40 : Prop :=
  E08_40_c1 ∧ E08_40_c2 ∧ E08_40_c3 ∧ E08_40_c4

theorem E08_40_holds : E08_40 := by
  unfold E08_40
  exact ⟨(by unfold E08_40_c1; exact @Lex.Immigration.expedited_iff), (by unfold E08_40_c2; exact @Lex.Immigration.refugee_hearing_of_ordinary), (by unfold E08_40_c3; exact @Lex.Immigration.removal_hearing_superior), (by unfold E08_40_c4; exact @Lex.Courts.Reform.band_both_justified)⟩

def E08_41_c1 : Prop :=
  ∀ (p β e : ℝ), p < 1 → 0 < β → e < 1 → Lex.Courts.finalErr p e < Lex.Courts.finalErr (p + (1 - p) * β) e

def E08_41_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ e₁ : ℝ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = e₀ * case b ∧ Lex.Courts.mass C R.wrong' b = e₁ * case b) → e₁ ≤ e₀ → R.burden < (e₀ - e₁) * R.stake case → C.Superior l' l

def E08_41 : Prop :=
  E08_41_c1 ∧ E08_41_c2

theorem E08_41_holds : E08_41 := by
  unfold E08_41
  exact ⟨(by unfold E08_41_c1; exact @Lex.Regulation.separation_lowers_error), (by unfold E08_41_c2; exact @Lex.Immigration.removal_hearing_superior)⟩

def E08_42_c1 : Prop :=
  ∀ (e r L d : ℝ), Lex.Immigration.stayLoss e r L d < Lex.Immigration.removedLoss e L ↔ d < e * r * L

def E08_42_c2 : Prop :=
  ∀ (qL pS H cL cS δ : ℝ), 0 ≤ qL → 0 ≤ pS * H + cS → pS * H + cS ≤ δ → 0 < cL → Lex.HumanRights.directLoss pS H cS < Lex.Regulation.exhaustDelayLoss qL pS H cL cS δ

def E08_42_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law), l' ∈ C.feasible → ∀ (s : C.State) (b : W.Being), C.suffering l' s b < C.suffering l s b → ¬C.consents l s b → C.expWelfare l b < C.expWelfare l' b → (∀ (b' : W.Being), C.expSuffering l' b' < C.expSuffering l b) → ¬C.ProtectsExAnte l

def E08_42 : Prop :=
  E08_42_c1 ∧ E08_42_c2 ∧ E08_42_c3

theorem E08_42_holds : E08_42 := by
  unfold E08_42
  exact ⟨(by unfold E08_42_c1; exact @Lex.Immigration.stay_better_iff), (by unfold E08_42_c2; exact @Lex.Regulation.exhaust_irreparable), (by unfold E08_42_c3; exact @Lex.HumanRights.return_fails_step0)⟩

def E08_43_c1 : Prop :=
  ∀ (q f k D : ℝ), 0 < Lex.Immigration.holdGain q f k D ↔ D < q * f * k

def E08_43_c2 : Prop :=
  ∀ (q k c D : ℝ), c < D → Lex.Immigration.reportLoss q 0 k c < D

def E08_43_c3 : Prop :=
  ∀ (q f' k c D : ℝ), D < Lex.Immigration.reportLoss q f' k c ↔ D - c < q * f' * k

def E08_43_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lBail lDet : C.Law), lBail ∈ C.feasible → C.act lBail = C.act lDet → (∀ (s : C.State) (b : W.Being), L.burden lBail s b ≤ L.burden lDet s b) → (∀ (s : C.State) (b : W.Being), L.receipt lDet s b ≤ L.receipt lBail s b) → (∃ s b, L.burden lBail s b < L.burden lDet s b) → ¬C.Justified lDet

def E08_43_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lScaled lUniform : C.Law), lScaled ∈ C.feasible → C.act lScaled = C.act lUniform → (∀ (s : C.State) (b : W.Being), L.burden lScaled s b ≤ L.burden lUniform s b) → (∀ (s : C.State) (b : W.Being), L.receipt lUniform s b ≤ L.receipt lScaled s b) → (∃ s b, L.burden lScaled s b < L.burden lUniform s b) → ¬C.Justified lUniform

def E08_43 : Prop :=
  E08_43_c1 ∧ E08_43_c2 ∧ E08_43_c3 ∧ E08_43_c4 ∧ E08_43_c5

theorem E08_43_holds : E08_43 := by
  unfold E08_43
  exact ⟨(by unfold E08_43_c1; exact @Lex.Immigration.hold_iff), (by unfold E08_43_c2; exact @Lex.Immigration.report_first), (by unfold E08_43_c3; exact @Lex.Immigration.detain_over_report_iff), (by unfold E08_43_c4; exact @Lex.CriminalProcedure.detention_not_justified), (by unfold E08_43_c5; exact @Lex.CriminalProcedure.uniform_bond_not_justified)⟩

def E08_44_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (i t : W.Being) (lU lB : C.Law), C.Harms i t lU lB → W.actor i → lB ∈ C.feasible → C.Superior lB lU ∧ ¬C.Justified lU

def E08_44_c2 : Prop :=
  ∀ (p aR H : ℝ), 0 < p → p < 1 / 2 → 0 < aR + H → Lex.Peace.ivalue p aR H < Lex.Peace.ivalue (Lex.Majority.maj3 p) aR H

def E08_44_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), holder R.checking = holder R.acting → ¬C.Superior l' l

def E08_44_c4 : Prop :=
  (Lex.Worlds.Tab3.mk3 (Fin 3) Lex.Peace.Models.wI Lex.Peace.Models.wI_le).Harms 0 2 1 2 ∧ (Lex.Worlds.Tab3.mk3 (Fin 3) Lex.Peace.Models.wI Lex.Peace.Models.wI_le).Harms 1 2 0 2 ∧ (Lex.Worlds.Tab3.mk3 (Fin 3) Lex.Peace.Models.wI Lex.Peace.Models.wI_le).Justified 2 ∧ ¬(Lex.Worlds.Tab3.mk3 (Fin 3) Lex.Peace.Models.wI Lex.Peace.Models.wI_le).Justified 1 ∧ ¬(Lex.Worlds.Tab3.mk3 (Fin 3) Lex.Peace.Models.wI Lex.Peace.Models.wI_le).Justified 0

def E08_44 : Prop :=
  E08_44_c1 ∧ E08_44_c2 ∧ E08_44_c3 ∧ E08_44_c4

theorem E08_44_holds : E08_44 := by
  unfold E08_44
  exact ⟨(by unfold E08_44_c1; exact @Lex.Peace.unilateral_not_justified), (by unfold E08_44_c2; exact @Lex.Peace.body_beats_unilateral), (by unfold E08_44_c3; exact @Lex.Peace.same_control_adds_nothing), (by unfold E08_44_c4; exact @Lex.Peace.Models.intervention_model)⟩

def E08_45_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (g t : W.Being) (lN lB : C.Law), C.Harms g t lN lB → W.actor g → lB ∈ C.feasible → C.Superior lB lN ∧ ¬C.Justified lN

def E08_45_c2 : Prop :=
  ∀ (q a R H : ℝ), q < 1 → 0 < a → (0 < Lex.Peace.ivalue q (a * R) H ↔ q * H / ((1 - q) * a) < R)

def E08_45 : Prop :=
  E08_45_c1 ∧ E08_45_c2

theorem E08_45_holds : E08_45 := by
  unfold E08_45
  exact ⟨(by unfold E08_45_c1; exact @Lex.Peace.atrocity_not_tolerated), (by unfold E08_45_c2; exact @Lex.Peace.rescue_threshold)⟩

def E08_46_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (k t : W.Being) (lV lR : C.Law), C.Harms k t lV lR → W.actor k → lR ∈ C.feasible → C.Superior lR lV ∧ ¬C.Justified lV

def E08_46_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), holder R.checking = holder R.acting → ¬C.Superior l' l

def E08_46_c3 : Prop :=
  ∀ (p aR H : ℝ), 0 < p → p < 1 → (Lex.Peace.ivalue p aR H < Lex.Peace.concur2 p aR H ↔ aR < H)

def E08_46_c4 : Prop :=
  ∀ (p aR H : ℝ), 0 < p → p < 1 / 2 → 0 < aR + H → Lex.Peace.ivalue p aR H < Lex.Peace.ivalue (Lex.Majority.maj3 p) aR H

def E08_46 : Prop :=
  E08_46_c1 ∧ E08_46_c2 ∧ E08_46_c3 ∧ E08_46_c4

theorem E08_46_holds : E08_46 := by
  unfold E08_46
  exact ⟨(by unfold E08_46_c1; exact @Lex.Treaties.self_veto), (by unfold E08_46_c2; exact @Lex.Treaties.self_judging_not_superior), (by unfold E08_46_c3; exact @Lex.Peace.veto_iff), (by unfold E08_46_c4; exact @Lex.Peace.body_beats_unilateral)⟩

def E08_47_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lW lP : C.Law) (d : C.State → W.Being → ℝ), Lex.International.War C lW lP d → lP ∈ C.feasible → ¬C.Justified lW

def E08_47_c2 : Prop :=
  ∀ (d h ε : ℝ), 0 < d → 0 < ε → 0 < h → h ≤ ε * d → 1 / (1 + ε) ≤ Lex.Defences.handBelief d h

def E08_47_c3 : Prop :=
  ∀ (d h μ : ℝ), 0 ≤ d → 0 < h → 0 ≤ μ → (Lex.Defences.Defends (Lex.Defences.reasonableLiab d h μ) μ h ↔ Lex.Defences.handBelief d h ≤ μ)

def E08_47_c4 : Prop :=
  ∀ (d h g : ℝ), 0 ≤ d → 0 < h → 0 < g → Lex.Defences.reasonableLiab d h 1 = 0 ∧ 0 < g - Lex.Defences.reasonableLiab d h 1

def E08_47 : Prop :=
  E08_47_c1 ∧ E08_47_c2 ∧ E08_47_c3 ∧ E08_47_c4

theorem E08_47_holds : E08_47 := by
  unfold E08_47
  exact ⟨(by unfold E08_47_c1; exact @Lex.Peace.preventive_war_not_justified), (by unfold E08_47_c2; exact @Lex.Peace.remote_threshold), (by unfold E08_47_c3; exact @Lex.Peace.anticipatory_iff), (by unfold E08_47_c4; exact @Lex.Peace.pretext_claim)⟩

def E08_48_c1 : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Finset ι) (π : ι → ℝ),
    (∀ i ∈ S, 0 ≤ π i) → (∀ i ∈ S, π i ≤ 1) → ∀ j ∈ S, ∏ i ∈ S, π i ≤ π j

def E08_48_c2 : Prop :=
  ∀ (ι : Type) (_inst : DecidableEq ι) (S : Finset ι) (π : ι → ℝ), (∀ i ∈ S, 0 ≤ π i) → (∀ i ∈ S, π i ≤ 1) → ∀ (j : ι), j ∈ S → ∀ (g k : ℝ), 0 < g + k → π j < g / (g + k) → 0 < Lex.International.attackGain (∏ i ∈ S, π i) g k

def E08_48_c3 : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 / 2 → 1 - p < 1 - Lex.Majority.maj3 p

def E08_48_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lS : C.Law) (w V c : W.Being → ℝ),
    Lex.International.Security C lN lS w V c →
      (∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lN s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) → C.Superior lS lN

def E08_48_c5 : Prop :=
  ∀ (ι : Type) (_inst : DecidableEq ι) (S : Finset ι) (π : ι → ℝ), (∀ i ∈ S, 0 ≤ π i) → (∀ i ∈ S, π i ≤ 1) → ∀ (j : ι), j ∈ S → ∀ (k : ℝ), k ≤ 1 → k * ∏ i ∈ S, π i ≤ π j

def E08_48_c6 : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Finset ι) (π : ι → ℝ),
    (∀ i ∈ S, 0 ≤ π i) →
      (∀ i ∈ S, π i ≤ 1) →
        ∀ j ∈ S,
          ∀ (k g k' : ℝ),
            k ≤ 1 → 0 < g + k' → π j < g / (g + k') → 0 < Lex.International.attackGain (k * ∏ i ∈ S, π i) g k'

def E08_48_c7 : Prop :=
  ∀ (ι : Type) (S : Finset ι) (π : ι → ℝ),
    (∀ i ∈ S, 0 ≤ π i) →
      (∀ i ∈ S, π i ≤ 1) →
        ∀ (p : ℝ), 0 < p → p < 1 / 2 → (1 - Lex.Majority.maj3 p) * ∏ i ∈ S, π i ≤ 1 - Lex.Majority.maj3 p

def E08_48 : Prop :=
  E08_48_c1 ∧ E08_48_c2 ∧ E08_48_c3 ∧ E08_48_c4 ∧ E08_48_c5 ∧ E08_48_c6 ∧ E08_48_c7

theorem E08_48_holds : E08_48 := by
  unfold E08_48
  exact ⟨(by unfold E08_48_c1; exact @Lex.Peace.volunteers_less_credible), (by unfold E08_48_c2; exact @Lex.Peace.coalition_undeters), (by unfold E08_48_c3; exact @Lex.Peace.pooled_more_credible), (by unfold E08_48_c4; exact @Lex.Peace.pooled_security_superior), (by unfold E08_48_c5; exact @Lex.Defence.national_vetoes_coalition), (by unfold E08_48_c6; exact @Lex.Defence.national_vetoes_undeter), (by unfold E08_48_c7; exact @Lex.Defence.accession_more_credible)⟩

def E08_49_c1 : Prop :=
  ∀ (ι : Type) (inst : Fintype ι) (inst_1 : DecidableEq ι) (θ : ι → ℝ) (B : ℝ → ℝ), Monotone B → ∀ (i₀ : ι), (∀ (i : ι), θ i ≤ θ i₀) → (∀ (i : ι), 0 ≤ θ i) → ∀ (G : ℝ), 0 ≤ G → (∀ (y : ℝ), 0 ≤ y → θ i₀ * B y - y ≤ θ i₀ * B G - G) → Lex.GlobalGoods.IsNash θ B (Pi.single (M := fun a => ℝ) i₀ G)

def E08_49_c2 : Prop :=
  ∀ (ι : Type) (inst : Fintype ι) (inst_1 : DecidableEq ι) (i₀ : ι) (G : ℝ), Eq (α := ℝ) (∑ j : ι, Pi.single (M := fun a => ℝ) i₀ G j : ℝ) (Pi.single (M := fun a => ℝ) i₀ G i₀ : ℝ)

def E08_49_c3 : Prop :=
  Lex.GlobalGoods.Models.cA.Superior Lex.GlobalGoods.Models.LA.perBeing Lex.GlobalGoods.Models.LA.nash ∧ Lex.GlobalGoods.Models.cA.Justified Lex.GlobalGoods.Models.LA.perBeing ∧ ¬Lex.GlobalGoods.Models.cA.Justified Lex.GlobalGoods.Models.LA.nash ∧ Lex.BadMinority Lex.GlobalGoods.Models.cA

def E08_49_c4 : Prop :=
  ∀ (p g k : ℝ), 0 < g + k → (Lex.International.attackGain (1 - Lex.Majority.maj3 p) g k ≤ 0 ↔ g / (g + k) ≤ 1 - Lex.Majority.maj3 p)

def E08_49_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lS : C.Law) (w V c : W.Being → ℝ),
    Lex.International.Security C lN lS w V c →
      (∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lN s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) → C.Superior lS lN

def E08_49 : Prop :=
  E08_49_c1 ∧ E08_49_c2 ∧ E08_49_c3 ∧ E08_49_c4 ∧ E08_49_c5

theorem E08_49_holds : E08_49 := by
  unfold E08_49
  exact ⟨(by unfold E08_49_c1; exact @Lex.GlobalGoods.largest_pays_all), (by unfold E08_49_c2; exact @Lex.GlobalGoods.largest_bears_all), (by unfold E08_49_c3; exact @Lex.GlobalGoods.Models.alliance_results), (by unfold E08_49_c4; exact @Lex.Peace.pooled_deters_iff), (by unfold E08_49_c5; exact @Lex.Peace.pooled_security_superior)⟩

def E08_50_c1 : Prop :=
  ∀ (σ D : ℝ), 0 < σ → σ ≤ 1 → 0 ≤ D → D ≤ D / σ

def E08_50_c2 : Prop :=
  ∀ (σ D : ℝ), 0 < σ → D / σ - D = D * (1 - σ) / σ

def E08_50_c3 : Prop :=
  ∀ (σ D g π : ℝ), 0 < σ → (g ≤ π * (σ * (D / σ)) ↔ g ≤ π * D)

def E08_50_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (H R : Finset W.Being) (lP lT : C.Law) (σ : ℝ), (∀ (s : C.State), ∀ b ∈ H, b ∉ R → C.welfare lP s b = C.welfare lT s b - σ) → (∀ (s : C.State) (b : W.Being), b ∉ H ∨ b ∈ R → C.welfare lP s b = C.welfare lT s b) → 0 < σ → (∃ b ∈ H, b ∉ R) → lT ∈ C.feasible → C.Superior lT lP ∧ ¬C.Justified lP

def E08_50_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lP lT : C.Law), lT ∈ C.feasible → ∀ (s : C.State) (b : W.Being), C.suffering lT s b < C.suffering lP s b → ¬C.consents lP s b → C.expWelfare lP b < C.expWelfare lT b → (∀ (b' : W.Being), C.expSuffering lT b' < C.expSuffering lP b) → ¬C.ProtectsExAnte lP

def E08_50_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (t : ℝ), (∃ l', C.Justified l' ∧ C.VeiledProtects l') → ∀ (lP : C.Law), ¬C.VeiledProtects lP → lP ∉ C.Cascade I t

def E08_50_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (H R : Finset W.Being) (lP lT : C.Law) (σ : ℝ), (∀ (s : C.State), ∀ b ∈ H, b ∉ R → C.welfare lP s b = C.welfare lT s b - σ) → (∀ (s : C.State) (b : W.Being), b ∉ H ∨ b ∈ R → C.welfare lP s b = C.welfare lT s b) → 0 < σ → (∃ b ∈ H, b ∉ R) → lT ∈ C.feasible → C.Superior lT lP ∧ ¬C.Justified lP

def E08_50_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (H R : Finset W.Being) (lP lT : C.Law) (σ : ℝ), (∀ (s : C.State), ∀ b ∈ H, b ∉ R → C.welfare lP s b = C.welfare lT s b - σ) → (∀ (s : C.State) (b : W.Being), b ∉ H ∨ b ∈ R → C.welfare lP s b = C.welfare lT s b) → 0 < σ → (∃ b ∈ H, b ∉ R) → lT ∈ C.feasible → C.Superior lT lP ∧ ¬C.Justified lP

def E08_50 : Prop :=
  E08_50_c1 ∧ E08_50_c2 ∧ E08_50_c3 ∧ E08_50_c4 ∧ E08_50_c5 ∧ E08_50_c6 ∧ E08_50_c7 ∧ E08_50_c8

theorem E08_50_holds : E08_50 := by
  unfold E08_50
  exact ⟨(by unfold E08_50_c1; exact @Lex.Peace.comprehensive_multiplier), (by unfold E08_50_c2; exact @Lex.Peace.bystander_burden), (by unfold E08_50_c3; exact @Lex.Peace.targeted_same_deterrence), (by unfold E08_50_c4; exact @Lex.Peace.targeted_sanctions_superior), (by unfold E08_50_c5; exact @Lex.Peace.comprehensive_fails_step0), (by unfold E08_50_c6; exact @Lex.Peace.comprehensive_not_in_cascade), (by unfold E08_50_c7; exact @Lex.Treaties.targeted_countermeasure), (by unfold E08_50_c8; exact @Lex.PublicDebt.targeted_sanction_superior)⟩

def E08_51_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), R.Progressive → R.Worth → C.Superior l' l

def E08_51_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), R.Progressive → R.Worth → C.Superior l' l

def E08_51_c3 : Prop :=
  ∀ (p r L qa qd H : ℝ), qa < qd → 0 < H → Lex.NationalSecurity.procCost p r L qa H < Lex.NationalSecurity.procCost p r L qd H

def E08_51_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (p r₀ rₐ : ℝ), 0 ≤ p → r₀ ≤ rₐ → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = p * (1 - r₀) * case b ∧ Lex.Courts.mass C R.wrong' b = p * (1 - rₐ) * case b) → R.burden < p * (rₐ - r₀) * R.stake case → C.Superior l' l

def E08_51 : Prop :=
  E08_51_c1 ∧ E08_51_c2 ∧ E08_51_c3 ∧ E08_51_c4

theorem E08_51_holds : E08_51 := by
  unfold E08_51
  exact ⟨(by unfold E08_51_c1; exact @Lex.Peace.listing_review_superior), (by unfold E08_51_c2; exact @Lex.Treaties.tribunal_superior), (by unfold E08_51_c3; exact @Lex.NationalSecurity.advocate_beats_disclosure), (by unfold E08_51_c4; exact @Lex.NationalSecurity.advocate_superior)⟩

def E08_52_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z Z' : Lex.Catastrophe.Hazard C) (lU lV lP : C.Law) (gU gV w z Q ρ : ℝ) (ε : ℕ → ℝ) (n₀ : ℕ), Lex.AIGovernance.Unverified Z ε ρ n₀ → C.Continues → Lex.LongRun.Leaky Z lU gU w → Lex.LongRun.Leaky Z' lV gV w → Lex.LongRun.Sure C lP z → w ≤ gU → w < gV → (∀ (n : ℕ), Z'.q n ≤ Q) → Q < 1 → w < z → C.Superior lV lU ∧ C.Superior lP lU

def E08_52_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z Z' : Lex.Catastrophe.Hazard C) (lU lV lP : C.Law) (gU gV w z Q ρ : ℝ) (ε : ℕ → ℝ) (n₀ : ℕ), Lex.AIGovernance.Unverified Z ε ρ n₀ → C.Continues → Lex.LongRun.Leaky Z lU gU w → Lex.LongRun.Leaky Z' lV gV w → Lex.LongRun.Sure C lP z → w ≤ gU → w < gV → (∀ (n : ℕ), Z'.q n ≤ Q) → Q < 1 → w < z → lV ∈ C.feasible ∨ lP ∈ C.feasible → ¬C.Justified lU

def E08_52_c3 : Prop :=
  ∀ (i₀ r : ℝ), 0 ≤ r → r < 1 → (Summable (α := ℝ) fun n => (1 - i₀) * r ^ n) ∧ ∑' (n : ℕ), (1 - i₀) * r ^ n = (1 - i₀) / (1 - r)

def E08_52_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Z : Lex.Catastrophe.Hazard C) (lV lP : C.Law) (g w z : ℝ) (ε : ℕ → ℝ), Lex.LongRun.IndependentLeaks Z ε → C.Continues → Lex.LongRun.Leaky Z lV g w → Lex.LongRun.Sure C lP z → w < z → w ≤ g → lP ∈ C.feasible → lV ∈ C.feasible → (∀ l ∈ C.feasible, l = lP ∨ l = lV) → (¬Summable ε → C.Superior lP lV ∧ ¬C.Justified lV) ∧ (Summable ε → (∑' (k : ℕ), ε k) * (g - w) < g - z → C.Justified lV)

def E08_52 : Prop :=
  E08_52_c1 ∧ E08_52_c2 ∧ E08_52_c3 ∧ E08_52_c4

theorem E08_52_holds : E08_52 := by
  unfold E08_52
  exact ⟨(by unfold E08_52_c1; exact @Lex.AIGovernance.unverified_rejected), (by unfold E08_52_c2; exact @Lex.AIGovernance.unverified_not_justified), (by unfold E08_52_c3; exact @Lex.AIGovernance.inspections_tighten), (by unfold E08_52_c4; exact @Lex.AIGovernance.stated_regime)⟩

def E08_53_c1 : Prop :=
  ∀ (V : ℝ) (c : ℝ → ℝ) (t : ℝ), ContinuousWithinAt c (Set.Iio t) t → Lex.Space.NoPreempt V c t → V - c t ≤ 0

def E08_53_c2 : Prop :=
  ∀ (V : ℝ) (c : ℝ → ℝ) (t : ℝ), ContinuousWithinAt c (Set.Iio t) t → 0 < V - c t → ∃ t' < t, 0 < V - c t'

def E08_53_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ) (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ), Lex.Space.Race C G lr base V c win t e → ∀ (s : C.State), ∀ b ∈ G, C.welfare lr s b ≤ base b

def E08_53_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ)
    (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ),
    Lex.Space.Race C G lr base V c win t e →
      ∀ la ∈ C.feasible,
        (∀ (s : C.State), ∀ b ∈ G, base b < C.welfare la s b) →
          (∀ (s : C.State), ∀ b ∉ G, C.welfare lr s b ≤ C.welfare la s b) → ¬C.Justified lr

def E08_53_c5 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Space.Models.wSole fun x x_1 => 2).Justified Bool.false ∧ (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Space.Models.wSole fun x x_1 => 2).Justified Bool.true

def E08_53 : Prop :=
  E08_53_c1 ∧ E08_53_c2 ∧ E08_53_c3 ∧ E08_53_c4 ∧ E08_53_c5

theorem E08_53_holds : E08_53 := by
  unfold E08_53
  exact ⟨(by unfold E08_53_c1; exact @Lex.Space.race_dissipates), (by unfold E08_53_c2; exact @Lex.Space.exists_preempt), (by unfold E08_53_c3; exact @Lex.Space.Race.welfare_le), (by unfold E08_53_c4; exact @Lex.Space.Race.not_justified), (by unfold E08_53_c5; exact @Lex.Space.Models.race_needed)⟩

def E08_54_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ)
    (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ),
    Lex.Space.Race C G lr base V c win t e →
      ∀ la ∈ C.feasible,
        (∀ (s : C.State), ∀ b ∈ G, base b < C.welfare la s b) →
          (∀ (s : C.State), ∀ b ∉ G, C.welfare lr s b ≤ C.welfare la s b) → ¬C.Justified lr

def E08_54_c2 : Prop :=
  ∀ (v b m : ℝ), Lex.Space.vickrey v b m ≤ Lex.Space.vickrey v v m

def E08_54_c3 : Prop :=
  ∀ (v m R : ℝ), R ≤ m → Lex.Space.vickrey v v m ≤ Max.max (v - R) 0

def E08_54 : Prop :=
  E08_54_c1 ∧ E08_54_c2 ∧ E08_54_c3

theorem E08_54_holds : E08_54 := by
  unfold E08_54
  exact ⟨(by unfold E08_54_c1; exact @Lex.Space.Race.not_justified), (by unfold E08_54_c2; exact @Lex.Space.vickrey_truthful), (by unfold E08_54_c3; exact @Lex.Space.vickrey_winner_le)⟩

def E08_55_c1 : Prop :=
  ∀ (m a : ℝ), 0 < m → 0 < a → a / (1 + 2 * m) < a / (1 + m)

def E08_55_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lO lF : C.Law) (m a t : ℝ), 0 ≤ m → lF ∈ C.feasible → t ≠ m * (a / (1 + 2 * m)) → ∀ (b₀ : W.Being), b₀ ∈ G → (∀ (s : C.State), ∀ b ∈ G, C.welfare lO s b = Lex.Space.orbitW m a ((a - t) / (1 + m))) → (∀ (s : C.State), ∀ b ∈ G, C.welfare lF s b = Lex.Space.orbitW m a (a / (1 + 2 * m))) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lO s b ≤ C.welfare lF s b) → ¬C.Justified lO

def E08_55_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lc lu : C.Law) (t g L : ℝ) (N : ℕ), 0 < L → C.Continues → (∀ (s : C.State) (b : W.Being), t ≤ C.welfare lc s b) → (∀ (b : W.Being), W.gen b ≤ N → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ g) → (∀ (b : W.Being), N < W.gen b → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ -L) → C.Superior lc lu

def E08_55_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lc lu : C.Law) (t g L : ℝ) (N : ℕ), 0 < L → C.Continues → lc ∈ C.feasible → (∀ (s : C.State) (b : W.Being), t ≤ C.welfare lc s b) → (∀ (b : W.Being), W.gen b ≤ N → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ g) → (∀ (b : W.Being), N < W.gen b → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ -L) → ¬C.Justified lu

def E08_55 : Prop :=
  E08_55_c1 ∧ E08_55_c2 ∧ E08_55_c3 ∧ E08_55_c4

theorem E08_55_holds : E08_55 := by
  unfold E08_55
  exact ⟨(by unfold E08_55_c1; exact @Lex.Space.orbit_overuse), (by unfold E08_55_c2; exact @Lex.Space.orbitFee_not_justified), (by unfold E08_55_c3; exact @Lex.Space.superior_of_tipping), (by unfold E08_55_c4; exact @Lex.Space.tipping_not_justified)⟩

def E08_57_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (lL lA : C.Law) (S F : Finset W.Being) (vS vF kL hL kA hA : ℝ), Lex.Cyberspace.Localization C lL lA S F vS vF kL hL kA hA → hA ≤ hL → kA < kL → (∃ b ∈ F, b ∉ S) → lA ∈ C.feasible → ¬C.Justified lL

def E08_57_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : Lex.Liberties C) (l : C.Law) (b : W.Being) (x : W.Liberty), ¬C.free l b x → L.lift l b x ∈ C.feasible → (∀ (s : C.State) (c : W.Being), c ≠ b → C.welfare l s c ≤ C.welfare (L.lift l b x) s c) → (∀ (s : C.State), ¬L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b) → (∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) → ¬C.ExAnteFreedom L.competent L.lift l

def E08_57_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : Lex.Liberties C) (l : C.Law) (b : W.Being) (x : W.Liberty), ¬C.free l b x → L.lift l b x ∈ C.feasible → (∀ (s : C.State) (c : W.Being), c ≠ b → C.welfare l s c ≤ C.welfare (L.lift l b x) s c) → (∀ (s : C.State), ¬L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b) → (∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) → ¬C.ExAnteFreedom L.competent L.lift l

def E08_57_c4 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal), Lex.Cyberspace.Localization (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.mk3 Unit Bool Unit Lex.Cyberspace.Models.wD (fun x x_1 x_2 => ()) fun x x_1 => True) Bool.false Bool.true {0} {1} 0 0 2 1 0 1 ∧ Lex.Contract.Justified (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.mk3 Unit Bool Unit Lex.Cyberspace.Models.wD (fun x x_1 x_2 => ()) fun x x_1 => True) Bool.true ∧ ¬Lex.Contract.Justified (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.mk3 Unit Bool Unit Lex.Cyberspace.Models.wD (fun x x_1 x_2 => ()) fun x x_1 => True) Bool.false ∧ Lex.BadMinority (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.mk3 Unit Bool Unit Lex.Cyberspace.Models.wD (fun x x_1 x_2 => ()) fun x x_1 => True)

def E08_57_c5 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal), Lex.Cyberspace.Localization (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.mk3 Unit Bool Unit Lex.Cyberspace.Models.wD0 (fun x x_1 x_2 => ()) fun x x_1 => True) Bool.false Bool.true {0} {1} 0 0 2 0 0 5 ∧ Lex.Contract.Justified (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.mk3 Unit Bool Unit Lex.Cyberspace.Models.wD0 (fun x x_1 x_2 => ()) fun x x_1 => True) Bool.false

def E08_57 : Prop :=
  E08_57_c1 ∧ E08_57_c2 ∧ E08_57_c3 ∧ E08_57_c4 ∧ E08_57_c5

theorem E08_57_holds : E08_57 := by
  unfold E08_57
  exact ⟨(by unfold E08_57_c1; exact @Lex.Cyberspace.Localization.not_justified), (by unfold E08_57_c2; exact @Lex.Cyberspace.own_data_move), (by unfold E08_57_c3; exact @Lex.International.restriction_rejected), (by unfold E08_57_c4; exact @Lex.Cyberspace.Models.localization_consistent), (by unfold E08_57_c5; exact @Lex.Cyberspace.Models.localization_needed)⟩

def E08_59_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (P : Finset W.Being) (lS lB : C.Law) (c v : C.State → ℝ), Lex.Treaties.Breach C P lS lB c v → P.Nonempty → (∃ s, v s < c s) → C.ParetoBetter lB lS

def E08_59_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (P : Finset W.Being) (lS lB : C.Law) (c v : C.State → ℝ), Lex.Treaties.Breach C P lS lB c v → P.Nonempty → (∃ s, v s < c s) → C.Superior lB lS

def E08_59_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (P : Finset W.Being) (lS lB : C.Law) (c v : C.State → ℝ), Lex.Treaties.Breach C P lS lB c v → P.Nonempty → (∃ s, v s < c s) → lB ∈ C.feasible → ¬C.Justified lS

def E08_59_c4 : Prop :=
  ∀ (p c v : ℝ), Lex.Contracts.sellerPay p c v 0 Bool.true < Lex.Contracts.sellerPay p c v 0 Bool.false ↔ v < c

def E08_59_c5 : Prop :=
  ∀ (v D : ℝ), (∀ (c : ℝ), Lex.Contracts.joint v c D = Lex.Contracts.joint v c v) ↔ D = v

def E08_59_c6 : Prop :=
  (Lex.Worlds.Tab3.mk3 Bool Lex.Treaties.Models.wU Lex.Treaties.Models.wU_le).Justified Bool.false

def E08_59 : Prop :=
  E08_59_c1 ∧ E08_59_c2 ∧ E08_59_c3 ∧ E08_59_c4 ∧ E08_59_c5 ∧ E08_59_c6

theorem E08_59_holds : E08_59 := by
  unfold E08_59
  exact ⟨(by unfold E08_59_c1; exact @Lex.Treaties.Breach.paretoBetter), (by unfold E08_59_c2; exact @Lex.Treaties.Breach.superior), (by unfold E08_59_c3; exact @Lex.Treaties.Breach.not_justified), (by unfold E08_59_c4; exact @Lex.Treaties.breach_iff), (by unfold E08_59_c5; exact @Lex.Treaties.damages_unique), (by unfold E08_59_c6; exact @Lex.Treaties.Models.breach_needs_compensation)⟩

def E08_60_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (lP : C.Law) (b : W.Being) (x : W.Liberty), ¬C.free lP b x → bySurrender lP b x → irreversible lP b x → ¬C.NoSurrenderEnforced bySurrender irreversible lP

def E08_60_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (F : Finset W.Being) (lP lW : C.Law) (c v : C.State → ℝ), Lex.Treaties.Breach C F lP lW c v → F.Nonempty → (∃ s, v s < c s) → lW ∈ C.feasible → C.Superior lW lP ∧ ¬C.Justified lP

def E08_60 : Prop :=
  E08_60_c1 ∧ E08_60_c2

theorem E08_60_holds : E08_60 := by
  unfold E08_60
  exact ⟨(by unfold E08_60_c1; exact @Lex.Treaties.perpetual_breaks_rule), (by unfold E08_60_c2; exact @Lex.Treaties.perpetual_not_justified)⟩

def E08_61_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (F : Finset W.Being) (lP lW : C.Law) (c v : C.State → ℝ), Lex.Treaties.Breach C F lP lW c v → F.Nonempty → (∃ s, v s < c s) → lW ∈ C.feasible → C.Superior lW lP ∧ ¬C.Justified lP

def E08_61_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (F : Finset W.Being) (lP lW : C.Law) (c v : C.State → ℝ), Lex.Treaties.Breach C F lP lW c v → F.Nonempty → (∃ s, v s < c s) → lW ∈ C.feasible → C.Superior lW lP ∧ ¬C.Justified lP

def E08_61 : Prop :=
  E08_61_c1 ∧ E08_61_c2

theorem E08_61_holds : E08_61 := by
  unfold E08_61
  exact ⟨(by unfold E08_61_c1; exact @Lex.Treaties.perpetual_not_justified), (by unfold E08_61_c2; exact @Lex.TradeII.stabilization_not_justified)⟩

def E08_62_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lY lX : C.Law) (τ lam : ℝ) (y : W.Being) (c : W.Being → ℝ), C.WastefulTransfers G lam → lX ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lY s b ≤ C.welfare lX s b) → (∀ (s : C.State), C.total G lX s = τ) → (∀ (s : C.State), ∀ b ∈ G, C.WithinReach s b (c b)) → (∀ (s : C.State), (lam - 1) * ∑ b ∈ G, Max.max (c b - C.welfare lX s b) 0 ≤ τ - ∑ b ∈ G, c b) → (∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lY s b ≤ C.mass * c b) → y ∈ G → ∀ (s₁ s₂ : C.State), C.welfare lY s₁ y ≠ C.welfare lY s₂ y → ¬C.Justified lY

def E08_62_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lY lX : C.Law) (τ lam R : ℝ) (y : W.Being), C.WastefulTransfers G lam → 1 ≤ lam → lX ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lY s b ≤ C.welfare lX s b) → (∀ (s : C.State), C.total G lX s = τ) → ∀ (c : W.Being → ℝ), (∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lY s b ≤ C.mass * c b) → (∀ (s : C.State), ∀ b ∈ G, C.WithinReach s b (c b)) → (∀ (s : C.State), C.received G (fun s b => c b - C.welfare lX s b) s ≤ R) → (lam - 1) * R ≤ τ - ∑ b ∈ G, c b → y ∈ G → ∀ (s₁ s₂ : C.State), C.welfare lY s₁ y ≠ C.welfare lY s₂ y → ¬C.Justified lY

def E08_62_c3 : Prop :=
  ∀ (k k' q L η η' : ℝ), k ≤ k' → η ≤ η' → 0 ≤ q * L → Lex.Torts.bearerCost k q L η ≤ Lex.Torts.bearerCost k' q L η'

def E08_62 : Prop :=
  E08_62_c1 ∧ E08_62_c2 ∧ E08_62_c3

theorem E08_62_holds : E08_62 := by
  unfold E08_62
  exact ⟨(by unfold E08_62_c1; exact @Lex.Migrate.TreatiesW.change_of_circumstances_W), (by unfold E08_62_c2; exact @Lex.Migrate.ContractsIIW.superiorRiskBearer_W), (by unfold E08_62_c3; exact @Lex.Torts.bearerCost_le)⟩

def E08_63_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), R.Progressive → R.Worth → C.Superior l' l

def E08_63_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), R.Progressive → R.Worth → C.Superior l' l

def E08_63_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), holder R.checking = holder R.acting → ¬C.Superior l' l

def E08_63 : Prop :=
  E08_63_c1 ∧ E08_63_c2 ∧ E08_63_c3

theorem E08_63_holds : E08_63 := by
  unfold E08_63
  exact ⟨(by unfold E08_63_c1; exact @Lex.Treaties.tribunal_superior), (by unfold E08_63_c2; exact @Lex.Checks.Remedy.superior), (by unfold E08_63_c3; exact @Lex.Treaties.self_judging_not_superior)⟩

def E08_64_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (k t : W.Being) (lF lU : C.Law), C.Harms k t lF lU → W.actor k → lU ∈ C.feasible → C.Superior lU lF ∧ ¬C.Justified lF

def E08_64_c2 : Prop :=
  ∀ (p N H : ℝ), 0 ≤ (1 - p) * N - p * H ↔ p * (N + H) ≤ N

def E08_64_c3 : Prop :=
  ∀ (p N : ℝ), 0 < p → ∃ H, (1 - p) * N - p * H < 0

def E08_64 : Prop :=
  E08_64_c1 ∧ E08_64_c2 ∧ E08_64_c3

theorem E08_64_holds : E08_64 := by
  unfold E08_64
  exact ⟨(by unfold E08_64_c1; exact @Lex.Treaties.functional_immunity), (by unfold E08_64_c2; exact @Lex.Treaties.envoy_sent_iff), (by unfold E08_64_c3; exact @Lex.Treaties.hostage_blocks)⟩

def E08_65_c1 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (H θ₁ θ₂ : ℝ), 0 < H → θ₁ < θ₂ → ∀ (x y : X), (∀ (z : X), c x + θ₁ * H * π x ≤ c z + θ₁ * H * π z) → (∀ (z : X), c y + θ₂ * H * π y ≤ c z + θ₂ * H * π z) → π y ≤ π x

def E08_65_c2 : Prop :=
  ∀ (D : Set ℝ) (c : ℝ → ℝ) (β β' x y : ℝ), β < β' → x ∈ D → y ∈ D → (∀ z ∈ D, β * z - c z ≤ β * x - c x) → (∀ z ∈ D, β' * z - c z ≤ β' * y - c y) → x ≤ y

def E08_65_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (g h : ℝ) (lA lT : C.Law),
    Lex.ConflictOfLaws.LossyShift C x y g h lA lT →
      x ≠ y → C.chance x = C.chance y → 0 ≤ g → g < h → W.actor x → lT ∈ C.feasible → ¬C.Justified lA

def E08_65 : Prop :=
  E08_65_c1 ∧ E08_65_c2 ∧ E08_65_c3

theorem E08_65_holds : E08_65 := by
  unfold E08_65
  exact ⟨(by unfold E08_65_c1; exact @Lex.ConflictOfLaws.more_liability_more_care), (by unfold E08_65_c2; exact @Lex.ConflictOfLaws.act_place_underprotects), (by unfold E08_65_c3; exact @Lex.ConflictOfLaws.loci_actus_rejected)⟩

def E08_66_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (k t : W.Being) (lU lC : C.Law), C.Harms k t lU lC → W.actor k → lC ∈ C.feasible → ¬C.Justified lU

def E08_66_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), R.Progressive → R.Worth → C.Superior l' l

def E08_66_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), R.Progressive → R.Worth → C.Superior l' l

def E08_66 : Prop :=
  E08_66_c1 ∧ E08_66_c2 ∧ E08_66_c3

theorem E08_66_holds : E08_66 := by
  unfold E08_66
  exact ⟨(by unfold E08_66_c1; exact @Lex.ConflictOfLaws.unconditional_recognition_rejected), (by unfold E08_66_c2; exact @Lex.ConflictOfLaws.recognition_review_superior), (by unfold E08_66_c3; exact @Lex.Checks.Remedy.superior)⟩

def E08_67_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (g h : ℝ) (lA lT : C.Law), Lex.ConflictOfLaws.LossyShift C x y g h lA lT → x ≠ y → C.chance x = C.chance y → 0 ≤ g → g < h → W.actor x → lT ∈ C.feasible → ¬C.Justified lA

def E08_67 : Prop :=
  E08_67_c1

theorem E08_67_holds : E08_67 := by
  unfold E08_67
  exact (by unfold E08_67_c1; exact @Lex.ConflictOfLaws.refusal_rejected)

def E08_68_c1 : Prop :=
  ∀ (g h : ℝ), (∃ ρ, h ≤ ρ ∧ ρ ≤ g) ↔ h ≤ g

def E08_68_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (g h : ℝ) (lA lT : C.Law), Lex.Contracts.ExploitativeTerm C x y g h lA lT → x ≠ y → C.chance x = C.chance y → 0 ≤ g → g < h → W.actor x → lT ∈ C.feasible → ¬C.Justified lA

def E08_68 : Prop :=
  E08_68_c1 ∧ E08_68_c2

theorem E08_68_holds : E08_68 := by
  unfold E08_68
  exact ⟨(by unfold E08_68_c1; exact @Lex.ConflictOfLaws.award_agreed_iff), (by unfold E08_68_c2; exact @Lex.ConflictOfLaws.unread_award_not_justified)⟩

def E08_69_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) (inst : DecidableEq E) (T : Lex.DueProcess.Trial C E), T.Severe → 0 < T.cost₂ id → ∀ (r : Finset E) (retried : E), retried ∈ r → 0 < T.pG retried + T.pI retried → T.post retried < T.tOf id → ¬C.Justified (T.law r)

def E08_69_c2 : Prop :=
  ∀ (f : ℝ), 0 < f → ∀ (n : ℕ), 2 ≤ n → f < ↑n * f

def E08_69_c3 : Prop :=
  ∀ (f₁ f₂ : ℝ), f₁ + Max.max (f₂ - f₁) 0 = Max.max f₁ f₂

def E08_69 : Prop :=
  E08_69_c1 ∧ E08_69_c2 ∧ E08_69_c3

theorem E08_69_holds : E08_69 := by
  unfold E08_69
  exact ⟨(by unfold E08_69_c1; exact @Lex.CriminalProcedure.retry_not_justified), (by unfold E08_69_c2; exact @Lex.ConflictOfLaws.cumulative_excess), (by unfold E08_69_c3; exact @Lex.ConflictOfLaws.credit_restores)⟩

def E08_70_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (k t : W.Being) (lU lC : C.Law), C.Harms k t lU lC → W.actor k → lC ∈ C.feasible → ¬C.Justified lU

def E08_70_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), R.Progressive → R.Worth → C.Superior l' l

def E08_70_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), holder R.checking = holder R.acting → ¬C.Superior l' l

def E08_70 : Prop :=
  E08_70_c1 ∧ E08_70_c2 ∧ E08_70_c3

theorem E08_70_holds : E08_70 := by
  unfold E08_70
  exact ⟨(by unfold E08_70_c1; exact @Lex.ConflictOfLaws.extradition_to_captured_rejected), (by unfold E08_70_c2; exact @Lex.ConflictOfLaws.extradition_review_superior), (by unfold E08_70_c3; exact @Lex.Checks.Remedy.same_holder_not_superior)⟩

def E08_71_c1 : Prop :=
  ∀ (g f r : ℝ), 0 < g → 0 < r → 0 * f < g ∧ (g ≤ r * f ↔ g / r ≤ f)

def E08_71 : Prop :=
  E08_71_c1

theorem E08_71_holds : E08_71 := by
  unfold E08_71
  exact (by unfold E08_71_c1; exact @Lex.ConflictOfLaws.aut_dedere_aut_judicare)

def E08_72_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lM lD lB : C.Law), lB ∈ C.feasible → C.Superior lB lD → (∀ (s : C.State) (b : W.Being), C.welfare lM s b ≤ C.welfare lD s b) → ¬C.Justified lM

def E08_72 : Prop :=
  E08_72_c1

theorem E08_72_holds : E08_72 := by
  unfold E08_72
  exact (by unfold E08_72_c1; exact @Lex.ConflictOfLaws.evidence_through_another)

def E08_73_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W), C.EqualBadChance → ∀ (holder : C.Office → W.Being) (lA lA' lB lB' : C.Law) (RA : Lex.Checks.Remedy C holder lA lA') (RB : Lex.Checks.Remedy C holder lB lB'), W.actor (holder RA.acting) → W.actor (holder RA.checking) → W.actor (holder RB.acting) → W.actor (holder RB.checking) → Lex.Checks.Independent C (holder RA.acting) (holder RA.checking) → Lex.Checks.Independent C (holder RB.acting) (holder RB.checking) → ∀ (κA κB : W.Being → ℝ), (∀ (s : C.State) (b : W.Being), RA.cost s b = κA b) → (∀ (s : C.State) (b : W.Being), RB.cost s b = κB b) → Eq (α := ℝ) (∑ b ∈ RA.affected, C.chance b * κA b) (∑ b ∈ RB.affected, C.chance b * κB b) → RA.harmMass = RB.harmMass → (RA.Worth ↔ RB.Worth)

def E08_73_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W), C.EqualBadChance → ∀ (holder : C.Office → W.Being) (lA lA' lB lB' : C.Law) (RA : Lex.Checks.Remedy C holder lA lA') (RB : Lex.Checks.Remedy C holder lB lB'), W.actor (holder RA.acting) → W.actor (holder RA.checking) → W.actor (holder RB.acting) → W.actor (holder RB.checking) → Lex.Checks.Independent C (holder RA.acting) (holder RA.checking) → Lex.Checks.Independent C (holder RB.acting) (holder RB.checking) → ∀ (κA κB : W.Being → ℝ), (∀ (s : C.State) (b : W.Being), RA.cost s b = κA b) → (∀ (s : C.State) (b : W.Being), RB.cost s b = κB b) → Eq (α := ℝ) (∑ b ∈ RA.affected, C.chance b * κA b) (∑ b ∈ RB.affected, C.chance b * κB b) → RA.harmMass = RB.harmMass → RA.Worth → RB.Progressive → C.Superior lB' lB

def E08_73_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (b : W.Being) (T : ℕ) (φ : ℝ → ℝ), 0 < C.chance b ∧ C.value T φ l = ∑ c ∈ W.upto T, C.chance c * C.expect φ l c

def E08_73_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) [inst : DecidableEq ι] (pol : W.Being → ι) (T : ℕ) (φ : ℝ → ℝ)
    (l : C.Law),
    C.value T φ l = ∑ p ∈ Finset.image pol (W.upto T), ∑ b ∈ W.upto T with pol b = p, C.chance b * C.expect φ l b

def E08_73_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law),
    l ∈ C.feasible →
      l' ∈ C.feasible →
        (∀ (s : C.State) (b : W.Being), C.welfare l' s b = C.welfare l s b) → (C.Justified l ↔ C.Justified l')

open scoped Classical in

def E08_73_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (b : W.Being) (T : ℕ) (gain : ℝ) (loss : W.Being → ℝ),
    (∀ c ∈ (W.upto T).erase b, C.chance c = C.chance b) →
      (C.chance b * gain ≤ ∑ c ∈ (W.upto T).erase b, C.chance c * loss c ↔ gain ≤ ∑ c ∈ (W.upto T).erase b, loss c)

def E08_73 : Prop :=
  E08_73_c1 ∧ E08_73_c2 ∧ E08_73_c3 ∧ E08_73_c4 ∧ E08_73_c5 ∧ E08_73_c6

theorem E08_73_holds : E08_73 := by
  unfold E08_73
  exact ⟨(by unfold E08_73_c1; exact @Lex.HumanRights.worth_same_everywhere), (by unfold E08_73_c2; exact @Lex.HumanRights.review_everywhere), (by unfold E08_73_c3; exact @Lex.HumanRights.standing_everywhere), (by unfold E08_73_c4; exact @Lex.International.value_by_polity), (by unfold E08_73_c5; exact @Lex.International.justified_iff_of_welfare), (by unfold E08_73_c6; exact @Lex.International.migration_persons)⟩

def E08_74_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), C.BadTogether (holder R.acting) (holder R.checking) → l ∈ C.feasible → (∃ s b, 0 < R.cost s b) → ¬C.Justified l'

def E08_74_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), C.BadTogether (holder R.acting) (holder R.checking) → ∀ (s : C.State) (b : W.Being), R.prevented s b = 0

def E08_74_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l : C.Law) (K : Lex.Control C), C.Justified l → Lex.Checks.CheckPremiseC C holder K → ∀ (og : C.Office), ∃ o', ¬Lex.HumanRights.OfPolity K holder og o' ∧ C.checks l o' og

def E08_74_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l : C.Law) (K : Lex.Control C), C.CheckedC holder K l → ∀ (og : C.Office), ∃ o', ¬Lex.HumanRights.OfPolity K holder og o' ∧ C.checks l o' og

def E08_74_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law), C.EqualBadChance → ∀ (R : Lex.Checks.Remedy C holder l l'), R.Progressive → W.actor (holder R.acting) → W.actor (holder R.checking) → Lex.Checks.Independent C (holder R.acting) (holder R.checking) → ∀ (κ : W.Being → ℝ), (∀ (s : C.State) (b : W.Being), R.cost s b = κ b) → ∑ b ∈ R.affected, C.chance b * κ b < Lex.Checks.badChance C (holder R.acting) * (1 - Lex.Checks.badChance C (holder R.acting)) * R.harmMass → C.Superior l' l

def E08_74_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law), C.Subsidiary l → ∀ (t : C.Task), C.affected t ⊆ C.scope (C.assigned l t) ∧ (∀ (j : C.Level), C.smaller j (C.assigned l t) → ¬C.able j t) ∧ ∀ (N : C.Level), (∃ b ∈ C.affected t, b ∉ C.scope N) → C.assigned l t ≠ N

def E08_74 : Prop :=
  E08_74_c1 ∧ E08_74_c2 ∧ E08_74_c3 ∧ E08_74_c4 ∧ E08_74_c5 ∧ E08_74_c6

theorem E08_74_holds : E08_74 := by
  unfold E08_74
  exact ⟨(by unfold E08_74_c1; exact @Lex.Checks.within_rejected), (by unfold E08_74_c2; exact @Lex.Checks.within_prevented_zero), (by unfold E08_74_c3; exact @Lex.HumanRights.justified_review_outside), (by unfold E08_74_c4; exact @Lex.HumanRights.review_outside), (by unfold E08_74_c5; exact @Lex.HumanRights.above_superior), (by unfold E08_74_c6; exact @Lex.ChecksOrder.review_level)⟩

def E08_75_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lI lS l0 : C.Law) (K : Lex.HumanRights.Complaint C lI lS l0) (s : C.State) (b : W.Being), C.welfare lS s b ≤ C.welfare lI s b

def E08_75_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lI lS l0 : C.Law) (K : Lex.HumanRights.Complaint C lI lS l0), C.Prefers lI lS

def E08_75_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lI lS l0 : C.Law) (K : Lex.HumanRights.Complaint C lI lS l0), (∃ s b, K.stops s ∧ ¬K.lodgedS s ∧ 0 < K.harm b) → C.Superior lI lS

def E08_75_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lI lS l0 : C.Law) (K : Lex.HumanRights.Complaint C lI lS l0), lI ∈ C.feasible → (∃ s b, K.stops s ∧ ¬K.lodgedS s ∧ 0 < K.harm b) → ¬C.Justified lS

def E08_75_c5 : Prop :=
  ∀ (qL pS H cL cS : ℝ), Lex.HumanRights.exhaustLoss qL pS H cL cS ≤ Lex.HumanRights.directLoss pS H cS ↔ cL ≤ (1 - qL) * (pS * H + cS)

def E08_75 : Prop :=
  E08_75_c1 ∧ E08_75_c2 ∧ E08_75_c3 ∧ E08_75_c4 ∧ E08_75_c5

theorem E08_75_holds : E08_75 := by
  unfold E08_75
  exact ⟨(by unfold E08_75_c1; exact @Lex.HumanRights.Complaint.welfare_le), (by unfold E08_75_c2; exact @Lex.HumanRights.Complaint.prefers), (by unfold E08_75_c3; exact @Lex.HumanRights.Complaint.superior), (by unfold E08_75_c4; exact @Lex.HumanRights.Complaint.stateOnly_not_justified), (by unfold E08_75_c5; exact @Lex.HumanRights.exhaust_le_direct_iff)⟩

open scoped Classical in

def E08_76_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (l l₁ l₂ : C.Law) (b₁ b₂ : W.Being)
    (T : ℕ),
    (∀ (s : C.State), C.welfare l s b₁ ≤ C.welfare l₁ s b₁) →
      (∀ (s : C.State), C.welfare l s b₂ ≤ C.welfare l₂ s b₂) →
        W.gen b₁ ≤ T →
          W.gen b₂ ≤ T →
            C.chance b₁ = C.chance b₂ →
              C.expWelfare l₁ b₁ - C.expWelfare l b₁ = C.expWelfare l₂ b₂ - C.expWelfare l b₂ →
                ∑ c ∈ (W.upto T).erase b₁, C.chance c * (C.expWelfare l c - C.expWelfare l₁ c) =
                    ∑ c ∈ (W.upto T).erase b₂, C.chance c * (C.expWelfare l c - C.expWelfare l₂ c) →
                  (C.valueP T id (C.judged compt l l₁ b₁) < C.value T id l ↔
                    C.valueP T id (C.judged compt l l₂ b₂) < C.value T id l)

def E08_76_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : Lex.Liberties C) (l : C.Law) (b : W.Being) (x : W.Liberty) (H : ℝ), ¬C.free l b x → L.lift l b x ∈ C.feasible → Lex.HumanRights.Refuge C l (L.lift l b x) b H → ¬C.WeighedFreedomStrict L.competent L.lift l

def E08_76_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (t : ℝ), (∃ l' ∈ C.cascadeSuffering, C.WeighedFreedomStrict I.competent I.lift l') → ∀ (l : C.Law) (b : W.Being) (x : W.Liberty) (H : ℝ), ¬C.free l b x → I.lift l b x ∈ C.feasible → Lex.HumanRights.Refuge C l (I.lift l b x) b H → l ∉ C.Cascade I t

open scoped Classical in

def E08_76_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (l l' : C.Law) (b : W.Being) (H : C.State → ℝ)
    (lam : ℝ),
    C.CostlyTransfers G lam →
      0 ≤ lam →
        l' ∈ C.feasible →
          b ∈ G →
            (∀ (s : C.State), ∀ c ∉ G, C.welfare l s c ≤ C.welfare l' s c) →
              (∀ (s : C.State), H s ≤ C.welfare l' s b - C.welfare l s b) →
                (∀ (s : C.State),
                    (lam - 1) * C.lossOf G l l' s + ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) ≤ H s) →
                  (∃ s,
                      (lam - 1) * C.lossOf G l l' s + ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) < H s) →
                    ¬C.Justified l

def E08_76_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law),
    l ∈ C.feasible →
      l' ∈ C.feasible →
        (∀ (s : C.State) (b : W.Being), C.welfare l' s b = C.welfare l s b) → (C.Justified l ↔ C.Justified l')

def E08_76 : Prop :=
  E08_76_c1 ∧ E08_76_c2 ∧ E08_76_c3 ∧ E08_76_c4 ∧ E08_76_c5

theorem E08_76_holds : E08_76 := by
  unfold E08_76
  exact ⟨(by unfold E08_76_c1; exact @Lex.HumanRights.same_harm_same_claim), (by unfold E08_76_c2; exact @Lex.HumanRights.return_fails_freedom_step), (by unfold E08_76_c3; exact @Lex.HumanRights.return_not_in_cascade), (by unfold E08_76_c4; exact @Lex.Migrate.HumanRightsW.return_rejected_with_sharing_W), (by unfold E08_76_c5; exact @Lex.International.justified_iff_of_welfare)⟩

def E08_77_c1 : Prop :=
  ∀ (ι : Type) (P : Finset ι) (κ q q' : ι → ℝ) (m : ℝ), (∀ i ∈ P, κ i * q' i = m) → Eq (α := ℝ) (∑ i ∈ P, q i) (∑ i ∈ P, q' i) → Lex.HumanRights.hostCost P κ q - Lex.HumanRights.hostCost P κ q' = ∑ i ∈ P, κ i * (q i - q' i) ^ 2 / 2

def E08_77_c2 : Prop :=
  ∀ (ι : Type) (P : Finset ι) (κ q q' : ι → ℝ) (m : ℝ), (∀ i ∈ P, 0 ≤ κ i) → (∀ i ∈ P, κ i * q' i = m) → Eq (α := ℝ) (∑ i ∈ P, q i) (∑ i ∈ P, q' i) → Lex.HumanRights.hostCost P κ q' ≤ Lex.HumanRights.hostCost P κ q

def E08_77_c3 : Prop :=
  ∀ (ι : Type) (P : Finset ι) (κ q q' : ι → ℝ) (m : ℝ), (∀ i ∈ P, 0 < κ i) → (∀ i ∈ P, κ i * q' i = m) → Eq (α := ℝ) (∑ i ∈ P, q i) (∑ i ∈ P, q' i) → (∃ i ∈ P, q i ≠ q' i) → Lex.HumanRights.hostCost P κ q' < Lex.HumanRights.hostCost P κ q

def E08_77_c4 : Prop :=
  ∀ (ι : Type) (P : Finset ι) (κ : ι → ℝ), (∀ i ∈ P, 0 < κ i) → P.Nonempty → ∀ (Q : ℝ), (∀ i ∈ P, κ i * Lex.HumanRights.quotaAlloc P κ Q i = Lex.HumanRights.quotaPrice P κ Q) ∧ ∑ i ∈ P, Lex.HumanRights.quotaAlloc P κ Q i = Q

def E08_77_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (l l' : C.Law) (κ0 : C.State → ℝ) (cFixed cMarket lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s = κ0 s - cFixed) → (∀ (s : C.State), C.total G l' s = κ0 s - cMarket) → (∀ (s : C.State), C.lossOf G l l' s ≤ M) → Max.max (lam - 1) 0 * M < cFixed - cMarket → ¬C.Justified l

def E08_77_c6 : Prop :=
  ∀ (D : Set ℝ) (c : ℝ → ℝ) (β β' x y : ℝ),
    β < β' → x ∈ D → y ∈ D → (∀ z ∈ D, β * z - c z ≤ β * x - c x) → (∀ z ∈ D, β' * z - c z ≤ β' * y - c y) → x ≤ y

def E08_77 : Prop :=
  E08_77_c1 ∧ E08_77_c2 ∧ E08_77_c3 ∧ E08_77_c4 ∧ E08_77_c5 ∧ E08_77_c6

theorem E08_77_holds : E08_77 := by
  unfold E08_77
  exact ⟨(by unfold E08_77_c1; exact @Lex.HumanRights.hostCost_gap), (by unfold E08_77_c2; exact @Lex.HumanRights.hostCost_le), (by unfold E08_77_c3; exact @Lex.HumanRights.hostCost_lt), (by unfold E08_77_c4; exact @Lex.HumanRights.market_clears), (by unfold E08_77_c5; exact @Lex.Migrate.HumanRightsW.quotas_not_justified_W), (by unfold E08_77_c6; exact @Lex.International.le_of_argmax)⟩

def E08_78_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lK lC : C.Law) (d : C.State → W.Being → ℝ), C.Spares lK lC d → lC ∈ C.feasible → C.Superior lC lK ∧ ¬C.Justified lK

def E08_78 : Prop :=
  E08_78_c1

theorem E08_78_holds : E08_78 := by
  unfold E08_78
  exact (by unfold E08_78_c1; exact @Lex.WarLaw.capture_superior)

def E08_79_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lRep lInd : C.Law) (d : C.State → W.Being → ℝ), C.Spares lRep lInd d → lInd ∈ C.feasible → C.Superior lInd lRep ∧ ¬C.Justified lRep

def E08_79_c2 : Prop :=
  ∀ (δ g R P : ℝ), 0 ≤ δ → δ < 1 → R - P ≤ 0 → 0 < g → ¬Lex.WarLaw.Complies δ g R P 0

def E08_79_c3 : Prop :=
  ∀ (δ g R P σ : ℝ), (1 - δ) * g + δ * (P - R) ≤ (1 - δ) * σ → Lex.WarLaw.Complies δ g R P σ

def E08_79_c4 : Prop :=
  ∀ (δ g R P σ σ' : ℝ), δ ≤ 1 → σ ≤ σ' → Lex.WarLaw.Complies δ g R P σ → Lex.WarLaw.Complies δ g R P σ'

def E08_79 : Prop :=
  E08_79_c1 ∧ E08_79_c2 ∧ E08_79_c3 ∧ E08_79_c4

theorem E08_79_holds : E08_79 := by
  unfold E08_79
  exact ⟨(by unfold E08_79_c1; exact @Lex.WarLaw.reprisals_rejected), (by unfold E08_79_c2; exact @Lex.WarLaw.reciprocity_fails_bad), (by unfold E08_79_c3; exact @Lex.WarLaw.liability_deters_bad), (by unfold E08_79_c4; exact @Lex.WarLaw.liability_widens)⟩

def E08_80_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lX lY : C.Law) (d : C.State → W.Being → ℝ), C.Spares lX lY d → lY ∈ C.feasible → C.Superior lY lX ∧ ¬C.Justified lX

def E08_80_c2 : Prop :=
  ∀ (eA eH n h : ℝ), 0 < n * h → (eA * (n * h) ≤ eH * (n * h) ↔ eA ≤ eH)

def E08_80_c3 : Prop :=
  ∀ (g S : ℝ), 0 < g → 0 * S < g

def E08_80_c4 : Prop :=
  ∀ (σ : ℝ), σ ≤ 1 → ∀ (N : ℕ), 1 - (1 - σ) ^ N ≤ ↑N * σ

def E08_80_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E₁ E₂ : Lex.Concentration.Exposure C) (l₁ l₂ : C.Law) (v H c π p : ℝ), E₁.Gives l₁ v (v - H) → E₂.Gives l₂ (v - c) (v - H) → E₁.p = π * p → E₂.p = π * p ^ 2 → 0 ≤ c → c ≤ H → (1 - E₂.p) * c < π * (p * (1 - p)) * H → C.Superior l₂ l₁

def E08_80 : Prop :=
  E08_80_c1 ∧ E08_80_c2 ∧ E08_80_c3 ∧ E08_80_c4 ∧ E08_80_c5

theorem E08_80_holds : E08_80 := by
  unfold E08_80
  exact ⟨(by unfold E08_80_c1; exact @Lex.WarLaw.autonomy_superior), (by unfold E08_80_c2; exact @Lex.WarLaw.misid_le_iff), (by unfold E08_80_c3; exact @Lex.WarLaw.delegation_undeters), (by unfold E08_80_c4; exact @Lex.WarLaw.review_slip_le), (by unfold E08_80_c5; exact @Lex.WarLaw.independent_review_superior)⟩

def E08_81_c1 : Prop :=
  ∀ (g k : ℝ), 0 < g → 0 < Lex.International.attackGain 0 g k

def E08_81_c2 : Prop :=
  ∀ (g k : ℝ), 0 < g → 0 < Lex.International.attackGain 0 g k

def E08_81_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lI lN : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ), C.Exception lI lN o G A hon → ∀ (lo hi : ℝ), C.Banded lI lN lo hi → lo < hi → ∀ (h : ℝ), (∀ (s : C.State), ¬C.bad s o → hon s ≤ h) → 0 ≤ h → 0 < A → h / (h + A) < C.pBad o / C.mass → C.Superior lN lI

def E08_81_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lI lN : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ), C.Exception lI lN o G A hon → ∀ (lo hi : ℝ), C.Banded lI lN lo hi → lo < hi → (∀ (s : C.State), ¬C.bad s o → hon s ≤ 0) → 0 < A → C.Superior lN lI

def E08_81_c5 : Prop :=
  ∀ (p N H : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ N + H → p * (N + H) ≤ N → p ^ 2 * (N + H) ≤ N

def E08_81_c6 : Prop :=
  ∃ (p : ℝ) (N : ℝ) (H : ℝ), 0 ≤ p ∧ p ≤ 1 ∧ N < p * (N + H) ∧ p ^ 2 * (N + H) ≤ N

def E08_81 : Prop :=
  E08_81_c1 ∧ E08_81_c2 ∧ E08_81_c3 ∧ E08_81_c4 ∧ E08_81_c5 ∧ E08_81_c6

theorem E08_81_holds : E08_81 := by
  unfold E08_81
  exact ⟨(by unfold E08_81_c1; exact @Lex.Treaties.immunity_undeters), (by unfold E08_81_c2; exact @Lex.WarLaw.immune_undeterred), (by unfold E08_81_c3; exact @Lex.WarLaw.no_immunity_superior), (by unfold E08_81_c4; exact @Lex.WarLaw.no_immunity_superior_of_warrant), (by unfold E08_81_c5; exact @Lex.WarLaw.warrant_keeps_travel), (by unfold E08_81_c6; exact @Lex.WarLaw.warrant_strictly_widens)⟩

def E08_82_c1 : Prop :=
  ∀ (Lim δ : ℕ) (S g : ℝ), Lim < δ → 0 < g → Lex.CriminalProcedure.sanctionAt Lim δ S < g

def E08_82_c2 : Prop :=
  ∀ (Lim δ : ℕ) (S : ℝ), Lex.CriminalProcedure.sanctionAt (δ + Lim) δ S = S

def E08_82_c3 : Prop :=
  ∀ (Er D H β Pr : ℝ) (err : ℕ → ℝ), (∀ (τ : ℕ), Er * err τ < Pr) → 0 ≤ D * H → 0 ≤ β → ∀ (τ : ℕ), Er * err τ < Pr + D * H * β ^ τ

def E08_82_c4 : Prop :=
  ∀ (Er D H β : ℝ) (err : ℕ → ℝ), 0 ≤ β → β < 1 → ∀ (e₀ : ℝ), (∀ (τ : ℕ), e₀ ≤ err τ) → 0 ≤ Er → 0 < Er * e₀ → ∀ᶠ (τ : ℕ) in Filter.atTop, ¬Lex.CriminalProcedure.OpenPays Er D H β err τ

def E08_82 : Prop :=
  E08_82_c1 ∧ E08_82_c2 ∧ E08_82_c3 ∧ E08_82_c4

theorem E08_82_holds : E08_82 := by
  unfold E08_82
  exact ⟨(by unfold E08_82_c1; exact @Lex.WarLaw.tenure_defeats_act_clock), (by unfold E08_82_c2; exact @Lex.WarLaw.reach_clock_keeps_sanction), (by unfold E08_82_c3; exact @Lex.WarLaw.disqualification_never_barred), (by unfold E08_82_c4; exact @Lex.CriminalProcedure.limitation_exists)⟩

def E08_83_c1 : Prop :=
  ∀ (g k : ℝ), 0 < g → 0 < Lex.International.attackGain 0 g k

def E08_83_c2 : Prop :=
  ∀ (π g k : ℝ), 0 < g + k → (Lex.International.attackGain π g k ≤ 0 ↔ g / (g + k) ≤ π)

def E08_83_c3 : Prop :=
  ∀ (a πN πI : ℝ), 0 ≤ a → πI ≤ πN → πI ≤ Lex.WarLaw.compChance a πN πI

def E08_83_c4 : Prop :=
  ∀ (a cN cI : ℝ), 0 ≤ a → cN ≤ cI → Lex.WarLaw.compCost a cN cI ≤ cI

def E08_83_c5 : Prop :=
  ∀ (a πN πI g k : ℝ), 0 ≤ a → πI ≤ πN → 0 ≤ g + k → Lex.International.attackGain πI g k ≤ 0 → Lex.International.attackGain (Lex.WarLaw.compChance a πN πI) g k ≤ 0

def E08_83 : Prop :=
  E08_83_c1 ∧ E08_83_c2 ∧ E08_83_c3 ∧ E08_83_c4 ∧ E08_83_c5

theorem E08_83_holds : E08_83 := by
  unfold E08_83
  exact ⟨(by unfold E08_83_c1; exact @Lex.WarLaw.captured_court_undeters), (by unfold E08_83_c2; exact @Lex.WarLaw.level_above_deters_iff), (by unfold E08_83_c3; exact @Lex.WarLaw.complementarity_deters), (by unfold E08_83_c4; exact @Lex.WarLaw.complementarity_cheaper), (by unfold E08_83_c5; exact @Lex.WarLaw.complementarity_keeps_deterrence)⟩

def E08_84_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (κ : C.State → ℝ) (lam M : ℝ) (_inst : Nonempty C.State) (lX lH : C.Law) (a c X : ℝ), C.CostlyTransfers G lam → 1 ≤ lam → lH ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lH s b) → (∀ (s : C.State), C.total G lX s = κ s + Lex.IPII.worldWelfare a c X) → (∀ (s : C.State), C.total G lH s = κ s + Lex.IPII.worldWelfare a c (a - c)) → (∀ (s : C.State), C.lossOf G lX lH s ≤ M) → (lam - 1) * M < Lex.IPII.worldWelfare a c (a - c) - Lex.IPII.worldWelfare a c X → ¬C.Justified lX

def E08_84_c2 : Prop :=
  ∀ (a c X : ℝ), Lex.IPII.worldWelfare a c (a - c) - Lex.IPII.worldWelfare a c X = (X - (a - c)) ^ 2 / 2

def E08_84_c3 : Prop :=
  ∀ (a c X : ℝ), Lex.IPII.worldWelfare a c X ≤ Lex.IPII.worldWelfare a c (a - c) ∧ (Lex.IPII.worldWelfare a c X = Lex.IPII.worldWelfare a c (a - c) ↔ X = a - c)

def E08_84_c4 : Prop :=
  ∀ (a c s X x x' : ℝ), 0 < s → X = a - c / s → Lex.IPII.polityWelfare a c s (X + s * (x' - x)) x' ≤ Lex.IPII.polityWelfare a c s X x

def E08_84_c5 : Prop :=
  ∀ (a c s s' : ℝ), 0 < s → s < 1 → 0 < c → s < s' → a - c / s < a - c ∧ a - c / s < a - c / s'

def E08_84_c6 : Prop :=
  ∀ (a c s X : ℝ),
    0 < s →
      Lex.IPII.polityWelfare a c s X X ≤ Lex.IPII.polityWelfare a c s (a - c) (a - c) ∧
        (X ≠ a - c → Lex.IPII.polityWelfare a c s X X < Lex.IPII.polityWelfare a c s (a - c) (a - c))

def E08_84_c7 : Prop :=
  (Lex.IPII.Models.mkM Lex.IPII.Models.wNH).Justified Bool.false ∧ ∀ (T : ℕ), (Lex.IPII.Models.mkM Lex.IPII.Models.wNH).value T id Bool.false < (Lex.IPII.Models.mkM Lex.IPII.Models.wNH).value T id Bool.true

def E08_84 : Prop :=
  E08_84_c1 ∧ E08_84_c2 ∧ E08_84_c3 ∧ E08_84_c4 ∧ E08_84_c5 ∧ E08_84_c6 ∧ E08_84_c7

theorem E08_84_holds : E08_84 := by
  unfold E08_84
  exact ⟨(by unfold E08_84_c1; exact @Lex.Migrate.IPIIW.term_not_justified_reach), (by unfold E08_84_c2; exact @Lex.IPII.world_gap), (by unfold E08_84_c3; exact @Lex.IPII.world_term_unique), (by unfold E08_84_c4; exact @Lex.IPII.nash_term), (by unfold E08_84_c5; exact @Lex.IPII.free_riding), (by unfold E08_84_c6; exact @Lex.IPII.harmonize_pareto), (by unfold E08_84_c7; exact @Lex.IPII.Models.harmonize_needs_transfers)⟩

def E08_85_c1 : Prop :=
  ∀ (ι : Type) (O : Type) (inst : Fintype ι) (wk : ι → Lex.IP.Work), (∀ (i : ι), (wk i).UniqueOpt) → ∀ (o : ι → O) (κ : O → ℝ), (∀ (p : O), 0 ≤ κ p) → ∀ (i j : ι), o i = o j → (wk i).least ≠ (wk j).least → (Lex.IP.Work.ruleTotal wk fun i => κ (o i)) < Lex.IP.Work.ruleTotal wk fun i => (wk i).least

def E08_85_c2 : Prop :=
  ∀ (a c s X : ℝ),
    0 < s →
      Lex.IPII.polityWelfare a c s X X ≤ Lex.IPII.polityWelfare a c s (a - c) (a - c) ∧
        (X ≠ a - c → Lex.IPII.polityWelfare a c s X X < Lex.IPII.polityWelfare a c s (a - c) (a - c))

def E08_85 : Prop :=
  E08_85_c1 ∧ E08_85_c2

theorem E08_85_holds : E08_85 := by
  unfold E08_85
  exact ⟨(by unfold E08_85_c1; exact @Lex.IPII.origin_rule_beaten), (by unfold E08_85_c2; exact @Lex.IPII.harmonize_pareto)⟩

def E08_86_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (lB lE : C.Law), lE ∈ C.feasible → ∀ (o : W.Being), (∀ (s : C.State), C.welfare lB s o < C.welfare lE s o) → (∀ (s : C.State) (b : W.Being), b ≠ o → C.welfare lB s b ≤ C.welfare lE s b) → ¬C.Justified lB

def E08_86_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) (_inst : Nonempty C.State) (G : Finset W.Being), C.CostlyTransfers G lam → 1 ≤ lam → ∀ (lB lO : C.Law), lO ∈ C.feasible → ∀ (κ : C.State → ℝ) (vf vd g M : ℝ), (∀ (s : C.State), ∀ b ∉ G, C.welfare lB s b ≤ C.welfare lO s b) → (∀ (s : C.State), C.total G lB s = κ s + (vd + g)) → (∀ (s : C.State), C.total G lO s = κ s + Lex.CulturalProperty.optionSurplus vf vd g) → (∀ (s : C.State), C.lossOf G lB lO s ≤ M) → (lam - 1) * M < Lex.CulturalProperty.optionSurplus vf vd g - (vd + g) → ¬C.Justified lB

def E08_86_c3 : Prop :=
  ∀ (vf vd g : ℝ), vd + g < vf → vd + g < Lex.CulturalProperty.optionSurplus vf vd g

def E08_86_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lR lD lB : C.Law), lB ∈ C.feasible → C.Superior lB lD → (∀ (s : C.State) (b : W.Being), C.welfare lR s b ≤ C.welfare lD s b) → ¬C.Justified lR

def E08_86_c5 : Prop :=
  ∀ (vf vd g : ℝ), vd + g ≤ Lex.CulturalProperty.optionSurplus vf vd g

def E08_86 : Prop :=
  E08_86_c1 ∧ E08_86_c2 ∧ E08_86_c3 ∧ E08_86_c4 ∧ E08_86_c5

theorem E08_86_holds : E08_86 := by
  unfold E08_86
  exact ⟨(by unfold E08_86_c1; exact @Lex.CulturalProperty.banNoAccess_not_justified), (by unfold E08_86_c2; exact @Lex.Migrate.CulturalPropertyW.costlyBan_not_justified_reach), (by unfold E08_86_c3; exact @Lex.CulturalProperty.option_gt_ban), (by unfold E08_86_c4; exact @Lex.ConflictOfLaws.no_recognition_through_another), (by unfold E08_86_c5; exact @Lex.CulturalProperty.option_ge_ban)⟩

end Lex.Clauses.Qual.Annex
