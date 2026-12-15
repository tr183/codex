import Lex.Associations
import Lex.Axioms
import Lex.BandsPeriods
import Lex.BoundedTransfers
import Lex.Clauses.Qual.FeaturesAnnex
import Lex.CommercialFinance
import Lex.Contracts
import Lex.ContractsII
import Lex.Corporations
import Lex.CorporationsIII
import Lex.CounterCivil
import Lex.Courts
import Lex.CriminalGeneral
import Lex.Employment
import Lex.EqualityII
import Lex.Family
import Lex.Insolvency
import Lex.Insurance
import Lex.Intermediaries
import Lex.Lineages
import Lex.Litigation
import Lex.Migrate.AssociationsW
import Lex.Migrate.CommercialFinanceW
import Lex.Migrate.EmploymentW
import Lex.Migrate.EqualityIIW
import Lex.Migrate.FamilyW
import Lex.Migrate.IntermediariesW
import Lex.Migrate.LitigationW
import Lex.Migrate.SuccessionW
import Lex.Migrate.TransportW
import Lex.Obligations
import Lex.Population
import Lex.PremiseFacts
import Lex.PropertyII
import Lex.QuickWins
import Lex.RankFree
import Lex.Rectification
import Lex.Speech
import Lex.Succession
import Lex.Torts
import Lex.TortsII
import Lex.Transport

set_option linter.unusedVariables false

universe u_1 u_2 u_3 u_4 u_5 u_6

namespace Lex.Clauses.Qual.Annex

def E04_71_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (O : Finset W.Being) (M : W.Being) (lN lG : C.Law) (base : W.Being → ℝ) (u0 V lam D κ sN sG : ℝ), Lex.Corporations.Agency C O M lN lG base u0 V lam D κ sN sG → κ < lam * D → O.Nonempty → Nonempty C.State → C.Superior lG lN

def E04_71_c2 : Prop :=
  ∀ (p0 p1 Y B : ℝ), p0 * Y ≤ p1 * (Y - B) ↔ p1 * B ≤ (p1 - p0) * Y

def E04_71 : Prop :=
  E04_71_c1 ∧ E04_71_c2

theorem E04_71_holds : E04_71 := by
  unfold E04_71
  exact ⟨(by unfold E04_71_c1; exact @Lex.CorporationsIII.sayOnPay_superior), (by unfold E04_71_c2; exact @Lex.CorporationsIII.owners_approve_iff)⟩

def E04_72_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lB lM : C.Law), Lex.CorporationsII.Menu C lA lB lM → (∃ s b, C.welfare lA s b < C.welfare lM s b) → lM ∈ C.feasible → ¬C.Justified lA

def E04_72_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lA lB : C.Law) (m : ℝ), Lex.CorporationsIII.Tunneling C G lA lB m → lB ∈ C.feasible → ¬C.Justified lA

def E04_72 : Prop :=
  E04_72_c1 ∧ E04_72_c2

theorem E04_72_holds : E04_72 := by
  unfold E04_72
  exact ⟨(by unfold E04_72_c1; exact @Lex.CorporationsIII.realSeat_not_justified), (by unfold E04_72_c2; exact @Lex.CorporationsIII.outsiderShift_not_justified)⟩

def E04_73_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lB lM : C.Law), Lex.CorporationsII.Menu C lA lB lM → (∃ s b, C.welfare lA s b < C.welfare lM s b) → lM ∈ C.feasible → ¬C.Justified lA

def E04_73 : Prop :=
  E04_73_c1

theorem E04_73_holds : E04_73 := by
  unfold E04_73
  exact (by unfold E04_73_c1; exact @Lex.CorporationsIII.realSeat_not_justified)

def E04_74_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (lX lF : C.Law) (b : W.Being), lF ∈ C.feasible → D.Only lX lF b → (∀ (s : C.State), C.welfare lX s b ≤ C.welfare lF s b) → (∃ s, C.welfare lX s b < C.welfare lF s b) → ¬C.Justified lX

def E04_74_c2 : Prop :=
  ¬Lex.Associations.Models.cA.Justified Lex.Associations.Models.LA.excl ∧ Lex.Associations.Models.cA.Justified Lex.Associations.Models.LA.must ∧ Lex.BadMinority Lex.Associations.Models.cA

def E04_74_c3 : Prop :=
  Lex.Associations.Models.cA2.Justified Lex.Associations.Models.LA.excl ∧ Lex.Associations.Models.cA2.Justified Lex.Associations.Models.LA.must ∧ Lex.BadMinority Lex.Associations.Models.cA2

def E04_74 : Prop :=
  E04_74_c1 ∧ E04_74_c2 ∧ E04_74_c3

theorem E04_74_holds : E04_74 := by
  unfold E04_74
  exact ⟨(by unfold E04_74_c1; exact @Lex.Associations.exclusionByDisapproval_not_justified), (by unfold E04_74_c2; exact @Lex.Associations.Models.cA_results), (by unfold E04_74_c3; exact @Lex.Associations.Models.cA2_results)⟩

def E04_75_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lE : C.Law) (R : Finset W.Being) (e : ℝ) (base loss : C.State → W.Being → ℝ), C.ExitCap lN lE R e base loss → lE ∈ C.feasible → (∃ s, ∃ r ∈ R, e < loss s r) → ¬C.Justified lN

def E04_75_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lE : C.Law) (R : Finset W.Being) (e : ℝ) (base loss : C.State → W.Being → ℝ), C.ExitCap lN lE R e base loss → ∀ (g : W.Being), W.actor g → R.Nonempty → (∀ (s : C.State), C.bad s g → ∀ r ∈ R, e < loss s r) → C.Superior lE lN

def E04_75_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lE : C.Law) (R : Finset W.Being) (e : ℝ) (base loss : C.State → W.Being → ℝ), C.ExitCap lN lE R e base loss → ∀ (g : W.Being), W.actor g → R.Nonempty → (∀ (s : C.State), C.bad s g → ∀ r ∈ R, e < loss s r) → C.Superior lE lN

def E04_75_c4 : Prop :=
  ¬(Lex.Associations.Models.cX (1 / 2)).Justified Lex.Associations.Models.LX.bar ∧ (Lex.Associations.Models.cX (1 / 2)).Justified Lex.Associations.Models.LX.leave ∧ Lex.BadMinority (Lex.Associations.Models.cX (1 / 2))

def E04_75_c5 : Prop :=
  (Lex.Associations.Models.cX 3).Justified Lex.Associations.Models.LX.bar ∧ (Lex.Associations.Models.cX 3).Justified Lex.Associations.Models.LX.leave ∧ Lex.BadMinority (Lex.Associations.Models.cX 3)

def E04_75 : Prop :=
  E04_75_c1 ∧ E04_75_c2 ∧ E04_75_c3 ∧ E04_75_c4 ∧ E04_75_c5

theorem E04_75_holds : E04_75 := by
  unfold E04_75
  exact ⟨(by unfold E04_75_c1; exact @Lex.Associations.noResignation_not_justified), (by unfold E04_75_c2; exact @Lex.Associations.resign_superior), (by unfold E04_75_c3; exact @Lex.Contract.ExitCap.hirschman), (by unfold E04_75_c4; exact @Lex.Associations.Models.cX_results), (by unfold E04_75_c5; exact @Lex.Associations.Models.cX2_results)⟩

def E04_76_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lQ lC : C.Law) (Δ x0 lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lC ∈ C.feasible → C.Surplus G k0 lQ (x0 + Δ) → C.Surplus G k0 lC x0 → (∀ (s : C.State), ∀ b ∉ G, C.welfare lQ s b ≤ C.welfare lC s b) → (∀ (s : C.State), C.lossOf G lQ lC s ≤ M) → Max.max (lam - 1) 0 * M < -Δ → ¬C.Justified lQ

def E04_76_c2 : Prop := type_of% @Lex.Associations.quota_takes

def E04_76_c3 : Prop :=
  ∀ (n a b q : ℝ), q * n < n - 1 → (n - 1) * a < b → q * n < n - 1 ∧ (n - 1) * a - b < 0

def E04_76_fix : Prop :=
  E04_76_c1 ∧ E04_76_c2 ∧ E04_76_c3

theorem E04_76_fix_holds : E04_76_fix := by
  unfold E04_76_fix
  exact ⟨(by unfold E04_76_c1; exact @Lex.Migrate.AssociationsW.nonuniform_not_justified_W), (by unfold E04_76_c2; exact @Lex.Associations.quota_takes), (by unfold E04_76_c3; exact @Lex.Associations.nonuniform_majority_waste)⟩

def E04_76 : Prop :=
  E04_76_fix ∧ NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_76_gap : Prop := NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_77_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (lX lF : C.Law) (b : W.Being), lF ∈ C.feasible → D.Only lX lF b → (∀ (s : C.State), C.welfare lX s b ≤ C.welfare lF s b) → (∃ s, C.welfare lX s b < C.welfare lF s b) → ¬C.Justified lX

def E04_77_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (lP lM : C.Law) (h : W.Being), lM ∈ C.feasible → D.Only lP lM h → (∀ (s : C.State), C.welfare lP s h ≤ C.welfare lM s h) → (∃ s, C.welfare lP s h < C.welfare lM s h) → ¬C.Justified lP

def E04_77 : Prop :=
  E04_77_c1 ∧ E04_77_c2

theorem E04_77_holds : E04_77 := by
  unfold E04_77
  exact ⟨(by unfold E04_77_c1; exact @Lex.Associations.useRestriction_not_justified), (by unfold E04_77_c2; exact @Lex.PropertyII.perpetual_not_justified)⟩

def E04_78_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lV lC : C.Law) (E k x0 lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lC ∈ C.feasible → C.Surplus G k0 lV x0 → C.Surplus G k0 lC (x0 + (E - k)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lV s b ≤ C.welfare lC s b) → (∀ (s : C.State), C.lossOf G lV lC s ≤ M) → Max.max (lam - 1) 0 * M < E - k → ¬C.Justified lV

def E04_78_c2 : Prop :=
  ∀ (α b : ℝ), 0 < α → 0 < b → ∃ E, 0 < E ∧ Lex.Associations.fedGain α b E ≤ 0

def E04_78_c3 : Prop :=
  ∀ (α b : ℝ), 0 < α → 0 ≤ b → ((∀ (E : ℝ), 0 < Lex.Associations.fedGain α b E ↔ 0 < E) ↔ b = 0)

def E04_78_fix : Prop :=
  E04_78_c1 ∧ E04_78_c2 ∧ E04_78_c3

theorem E04_78_fix_holds : E04_78_fix := by
  unfold E04_78_fix
  exact ⟨(by unfold E04_78_c1; exact @Lex.Migrate.AssociationsW.vetoByStake_not_justified_W), (by unfold E04_78_c2; exact @Lex.Associations.fed_refuses_value), (by unfold E04_78_c3; exact @Lex.Associations.fed_aligned_iff)⟩

def E04_78 : Prop :=
  E04_78_fix ∧ NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_78_gap : Prop := NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_79_c1 : Prop :=
  ∀ (q r L e h : ℝ), L ≤ e → (Lex.Courts.withReview q r L e h < Lex.Courts.noReview q L e ↔ h < q * r * L)

def E04_79_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lD lR : C.Law) (q r L e h x0 lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lR ∈ C.feasible → C.Surplus G k0 lD (x0 - Lex.Courts.noReview q L e) → C.Surplus G k0 lR (x0 - Lex.Courts.withReview q r L e h) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lD s b ≤ C.welfare lR s b) → (∀ (s : C.State), C.lossOf G lD lR s ≤ M) → Max.max (lam - 1) 0 * M < q * r * Min.min L e - h → ¬C.Justified lD

def E04_79_c3 : Prop :=
  ∀ (q r L e e' : ℝ), 0 ≤ q → 0 ≤ r → e ≤ e' → q * r * Min.min L e ≤ q * r * Min.min L e'

def E04_79_c4 : Prop :=
  ∀ (q r L e h : ℝ), 0 ≤ q → 0 ≤ r → q * r * e ≤ h → ¬Lex.Courts.withReview q r L e h < Lex.Courts.noReview q L e

def E04_79_fix : Prop :=
  E04_79_c1 ∧ E04_79_c2 ∧ E04_79_c3 ∧ E04_79_c4

theorem E04_79_fix_holds : E04_79_fix := by
  unfold E04_79_fix
  exact ⟨(by unfold E04_79_c1; exact @Lex.Courts.sole_gate_review_iff), (by unfold E04_79_c2; exact @Lex.Migrate.AssociationsW.noReview_not_justified_W), (by unfold E04_79_c3; exact @Lex.Courts.review_value_mono_exit), (by unfold E04_79_c4; exact @Lex.Courts.cheap_exit_review_idle)⟩

def E04_79 : Prop :=
  E04_79_fix ∧ NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_79_gap : Prop := NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_80_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lI lN : C.Law) (x n q v H ν φ κ c lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lN ∈ C.feasible → C.Surplus G k0 lI (x + n * Lex.Intermediaries.immW q v H) → C.Surplus G k0 lN (x + n * Lex.Intermediaries.ntW q v H ν φ κ c) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lI s b ≤ C.welfare lN s b) → (∀ (s : C.State), C.lossOf G lI lN s ≤ M) → Max.max (lam - 1) 0 * M < n * Lex.Intermediaries.ntW q v H ν φ κ c - n * Lex.Intermediaries.immW q v H → ¬C.Justified lI

def E04_80_c2 : Prop :=
  ∀ (q v H ν φ κ c : ℝ), Lex.Intermediaries.immW q v H < Lex.Intermediaries.ntW q v H ν φ κ c ↔ (1 - q) * v * φ * (1 - κ) + c < q * H * ν

def E04_80_c3 : Prop :=
  ∀ (q v H : ℝ), (1 - q) * v < q * H → Lex.Intermediaries.immW q v H < 0

def E04_80_c4 : Prop :=
  ∀ (a b : ℝ), a + b ≤ 2 * Max.max a b

def E04_80_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lI lN : C.Law) (x n q v H ν φ κ c lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lI ∈ C.feasible → C.Surplus G k0 lN (x + n * Lex.Intermediaries.ntW q v H ν φ κ c) → C.Surplus G k0 lI (x + n * Lex.Intermediaries.immW q v H) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lI s b) → (∀ (s : C.State), C.lossOf G lN lI s ≤ M) → Max.max (lam - 1) 0 * M < n * Lex.Intermediaries.immW q v H - n * Lex.Intermediaries.ntW q v H ν φ κ c → ¬C.Justified lN

def E04_80_fix : Prop :=
  E04_80_c1 ∧ E04_80_c2 ∧ E04_80_c3 ∧ E04_80_c4 ∧ E04_80_c5

theorem E04_80_fix_holds : E04_80_fix := by
  unfold E04_80_fix
  exact ⟨(by unfold E04_80_c1; exact @Lex.Migrate.IntermediariesW.immunity_not_justified_W), (by unfold E04_80_c2; exact @Lex.Intermediaries.nt_beats_immunity_iff), (by unfold E04_80_c3; exact @Lex.Intermediaries.immunity_underremoves), (by unfold E04_80_c4; exact @Lex.Intermediaries.one_rule_for_all_labels), (by unfold E04_80_c5; exact @Lex.Migrate.IntermediariesW.nt_not_justified_W)⟩

def E04_80 : Prop :=
  E04_80_fix ∧ NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_80_gap : Prop := NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_81_c1 : Prop :=
  ∀ (α q v H : ℝ), α * ((1 - q) * v) < q * H → Lex.Intermediaries.strictW α q v H = 0

def E04_81_c2 : Prop :=
  ∀ (α q v H : ℝ), α * ((1 - q) * v) < q * H → q * H < (1 - q) * v → Lex.Intermediaries.strictW α q v H < Lex.Intermediaries.immW q v H

def E04_81_c3 : Prop :=
  ∀ (α q v : ℝ), 0 ≤ α → α < 1 → 0 < q → 0 < (1 - q) * v → ∃ H, α * ((1 - q) * v) < q * H ∧ q * H < (1 - q) * v

def E04_81_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lS lI : C.Law) (x n α q v H lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lI ∈ C.feasible → C.Surplus G k0 lS (x + n * Lex.Intermediaries.strictW α q v H) → C.Surplus G k0 lI (x + n * Lex.Intermediaries.immW q v H) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b ≤ C.welfare lI s b) → (∀ (s : C.State), C.lossOf G lS lI s ≤ M) → Max.max (lam - 1) 0 * M < n * Lex.Intermediaries.immW q v H - n * Lex.Intermediaries.strictW α q v H → ¬C.Justified lS

def E04_81_c5 : Prop :=
  ∀ (q v H : ℝ), Lex.Intermediaries.strictW 1 q v H = Lex.Intermediaries.immW q v H ∧ 0 ≤ Lex.Intermediaries.immW q v H ∨ Lex.Intermediaries.strictW 1 q v H = 0 ∧ Lex.Intermediaries.immW q v H < 0

def E04_81_fix : Prop :=
  E04_81_c1 ∧ E04_81_c2 ∧ E04_81_c3 ∧ E04_81_c4 ∧ E04_81_c5

theorem E04_81_fix_holds : E04_81_fix := by
  unfold E04_81_fix
  exact ⟨(by unfold E04_81_c1; exact @Lex.Intermediaries.strict_removes), (by unfold E04_81_c2; exact @Lex.Intermediaries.collateral_censorship), (by unfold E04_81_c3; exact @Lex.Intermediaries.collateral_band_nonempty), (by unfold E04_81_c4; exact @Lex.Migrate.IntermediariesW.strict_not_justified_W), (by unfold E04_81_c5; exact @Lex.Intermediaries.strict_no_collateral)⟩

def E04_81 : Prop :=
  E04_81_fix ∧ NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_81_gap : Prop := NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_82_c1 : Prop :=
  ∀ (q v H d f m : ℝ), Lex.Intermediaries.immW q v H < Lex.Intermediaries.monW q v H d f m ↔ m + (1 - q) * v * f < q * H * d

def E04_82_c2 : Prop :=
  ∀ (q v H d f m : ℝ), q * H * d ≤ m → 0 ≤ (1 - q) * v * f → Lex.Intermediaries.monW q v H d f m ≤ Lex.Intermediaries.immW q v H

def E04_82_c3 : Prop :=
  ∀ (v H d f m : ℝ), Lex.Intermediaries.immW 1 v H < Lex.Intermediaries.monW 1 v H d f m ↔ m < H * d

def E04_82 : Prop :=
  E04_82_c1 ∧ E04_82_c2 ∧ E04_82_c3

theorem E04_82_holds : E04_82 := by
  unfold E04_82
  exact ⟨(by unfold E04_82_c1; exact @Lex.Intermediaries.monitoring_worth_iff), (by unfold E04_82_c2; exact @Lex.Intermediaries.monitoring_not_worth_of_rare), (by unfold E04_82_c3; exact @Lex.Intermediaries.monitoring_of_known)⟩

def E04_83_c1 : Prop :=
  ∀ (g S A : ℝ), 0 < g → ¬Lex.Intermediaries.Deters g 0 S A

def E04_83_c2 : Prop :=
  ∀ (g π S A : ℝ), 0 ≤ π → π ≤ 1 → 0 ≤ A → A < g → ¬Lex.Intermediaries.Deters g π S A

def E04_83_c3 : Prop :=
  ∀ (g S A : ℝ), g ≤ S → g ≤ A → Lex.Intermediaries.Deters g 1 S A

def E04_83 : Prop :=
  E04_83_c1 ∧ E04_83_c2 ∧ E04_83_c3

theorem E04_83_holds : E04_83 := by
  unfold E04_83
  exact ⟨(by unfold E04_83_c1; exact @Lex.Intermediaries.anonymous_undeterred), (by unfold E04_83_c2; exact @Lex.Intermediaries.judgmentProof_undeterred), (by unfold E04_83_c3; exact @Lex.Intermediaries.disclosure_deters)⟩

def E04_84_c1 : Prop :=
  ∀ (gT gL ℓ : ℝ), gT < ℓ → 0 < gT + gL → 0 < 0 - (gT - ℓ) ∧ 0 - (gT + gL) < 0

def E04_84_c2 : Prop :=
  ∀ (Θ : Type) (Z : Type) (A : Type) (inst : Fintype Θ) (inst_1 : Fintype Z) (inst_2 : Fintype A) (inst_3 : Nonempty A) (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → Z → ℝ), Lex.Speech.value π u (Lex.Speech.garble P Lex.TortsII.noStatement) ≤ Lex.Speech.value π u P

def E04_84_c3 : Prop :=
  ∀ (Θ : Type) (X : Type) (Y : Type) (A : Type) (inst : Fintype Θ) (inst_1 : Fintype X) (inst_2 : Fintype Y) (inst_3 : Fintype A) (inst_4 : Nonempty A) (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) (M : X → Y → ℝ), Lex.Speech.Stochastic M → Lex.Speech.value π u (Lex.Speech.garble P M) ≤ Lex.Speech.value π u P

def E04_84_c4 : Prop := type_of% @Lex.Speech.speech_boundary

def E04_84 : Prop :=
  E04_84_c1 ∧ E04_84_c2 ∧ E04_84_c3 ∧ E04_84_c4

theorem E04_84_holds : E04_84 := by
  unfold E04_84
  exact ⟨(by unfold E04_84_c1; exact @Lex.TortsII.truth_defence), (by unfold E04_84_c2; exact @Lex.TortsII.disclosure_value), (by unfold E04_84_c3; exact @Lex.Speech.blackwell), (by unfold E04_84_c4; exact @Lex.Speech.speech_boundary)⟩

def E04_85_c1 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (k L m : ℝ), 0 ≤ m → m ≤ 1 → k ≤ m * L → m * φ (-L) + (1 - m) * φ 0 ≤ φ (-k)

def E04_85_c2 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (k L m : ℝ), m ≤ 1 → 0 ≤ L → L ≤ k → φ (-k) ≤ m * φ (-L) + (1 - m) * φ 0

def E04_85_c3 : Prop :=
  ∀ (k L m : ℝ), 0 < m → 0 ≤ k → m * L < k → k < L → -k < -(m * L) ∧ m * Min.min (-L) (-k) + (1 - m) * Min.min 0 (-k) < Min.min (-k) (-k)

def E04_85 : Prop :=
  E04_85_c1 ∧ E04_85_c2 ∧ E04_85_c3

theorem E04_85_holds : E04_85 := by
  unfold E04_85
  exact ⟨(by unfold E04_85_c1; exact @Lex.Family.test_preferred), (by unfold E04_85_c2; exact @Lex.Family.proxy_preferred), (by unfold E04_85_c3; exact @Lex.Family.test_proxy_split)⟩

def E04_86_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lE lV lN : C.Law) (x y : W.Being), C.ParetoBetter lV lN → Lex.Contracts.ConsentDefect C x y lE lV → x ≠ y → C.chance x = C.chance y → W.actor x → (∀ (s : C.State), C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y) → lV ∈ C.feasible → ¬C.Justified lN ∧ ¬C.Justified lE

def E04_86_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (lE lV : C.Law), Lex.Contracts.ConsentDefect C x y lE lV → x ≠ y → C.chance x = C.chance y → W.actor x → (∀ (s : C.State), C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y) → lV ∈ C.feasible → ¬C.Justified lE

def E04_86_c3 : Prop :=
  Lex.Contracts.ConsentDefect Lex.Family.Small.cM 0 3 Lex.Family.Small.CLaw.enforce Lex.Family.Small.CLaw.voidable ∧ ¬Lex.Family.Small.cM.Justified Lex.Family.Small.CLaw.void ∧ ¬Lex.Family.Small.cM.Justified Lex.Family.Small.CLaw.enforce ∧ Lex.Family.Small.cM.Justified Lex.Family.Small.CLaw.voidable

def E04_86 : Prop :=
  E04_86_c1 ∧ E04_86_c2 ∧ E04_86_c3

theorem E04_86_holds : E04_86 := by
  unfold E04_86
  exact ⟨(by unfold E04_86_c1; exact @Lex.Family.voidable_not_void_not_binding), (by unfold E04_86_c2; exact @Lex.Contracts.ConsentDefect.not_justified), (by unfold E04_86_c3; exact @Lex.Family.Small.capacity_world)⟩

def E04_87_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (lE lV : C.Law), Lex.Contracts.ConsentDefect C x y lE lV → x ≠ y → C.chance x = C.chance y → W.actor x → (∀ (s : C.State), C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y) → lV ∈ C.feasible → ¬C.Justified lE

def E04_87_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (lE lV : C.Law), Lex.Contracts.ConsentDefect C x y lE lV → x ≠ y → C.chance x = C.chance y → W.actor x → (∀ (s : C.State), C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y) → lV ∈ C.feasible → ¬C.Justified lE

def E04_87_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (accept refuse : C.Action) (p e f : ℝ), W.actor b → C.selfish s b → C.Choice l s b accept refuse p (f - e) → e < f → C.act l s b ≠ refuse

def E04_87_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (accept refuse : C.Action) (p e : ℝ), W.actor b → C.selfish s b → C.Choice l s b accept refuse p (0 - e) → 0 < e → C.act l s b ≠ accept

def E04_87 : Prop :=
  E04_87_c1 ∧ E04_87_c2 ∧ E04_87_c3 ∧ E04_87_c4

theorem E04_87_holds : E04_87 := by
  unfold E04_87
  exact ⟨(by unfold E04_87_c1; exact @Lex.Insolvency.exploitedSurety_not_justified), (by unfold E04_87_c2; exact @Lex.Contracts.ConsentDefect.not_justified), (by unfold E04_87_c3; exact @Lex.Insolvency.selfish_guarantees), (by unfold E04_87_c4; exact @Lex.Insolvency.selfish_refuses_unpaid)⟩

def E04_88_c1 : Prop :=
  ∀ (w d pL pH : ℝ), 0 < pL * d → (1 - pH) * (w - pL * d) + pH * (w - pL * d - d) < w - pH * d

def E04_88_c2 : Prop :=
  ∀ (w d pL pH : ℝ), pH ≠ 0 → (1 - pH) * (w - pL * d) + pH * (w - pL * d - d + pL / pH * d) = w - pH * d

def E04_88_c3 : Prop :=
  ∀ (φ : ℝ → ℝ), ConcaveOn ℝ Set.univ φ → ∀ (w d pL pH : ℝ), 0 < pH → pH ≤ 1 → (1 - pH) * φ (w - pL * d) + pH * φ (w - pL * d - d + pL / pH * d) ≤ φ (w - pH * d)

def E04_88 : Prop :=
  E04_88_c1 ∧ E04_88_c2 ∧ E04_88_c3

theorem E04_88_holds : E04_88 := by
  unfold E04_88
  exact ⟨(by unfold E04_88_c1; exact @Lex.Insurance.avoidance_mean_lt), (by unfold E04_88_c2; exact @Lex.Insurance.concealment_mean_eq), (by unfold E04_88_c3; exact @Lex.Insurance.proportional_no_gain)⟩

def E04_89_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lD : C.Law) (x y : W.Being), Lex.CriminalGeneral.EasyRescue C lN lD x y → lD ∈ C.feasible → ¬C.Justified lN

def E04_89_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lD : C.Law) (x y : W.Being), Lex.CriminalGeneral.EasyRescue C lN lD x y → C.Superior lD lN

def E04_89_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b y : W.Being) (x : W.Liberty), ¬C.free l b x → lift l b x ∈ C.feasible → b ≠ y → C.chance b = C.chance y → ∀ (c H : C.State → ℝ), (∀ (s : C.State), 0 ≤ c s) → (∀ (s : C.State), C.welfare (lift l b x) s b = C.welfare l s b + c s) → (∀ (s : C.State), C.welfare (lift l b x) s y = C.welfare l s y - H s) → (∀ (s : C.State) (a : W.Being), a ≠ b → a ≠ y → C.welfare (lift l b x) s a = C.welfare l s a) → LE.le (α := ℝ) (∑ s ∈ C.states, C.prob s * H s) (∑ s ∈ C.states, C.prob s * c s) → ¬C.WeighedFreedomStrict compt lift l

def E04_89_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lD : C.Law) (x y : W.Being), Lex.CriminalGeneral.EasyRescue C lN lD x y → lD ∈ C.feasible → C.Superior lD lN ∧ ¬C.Justified lN

def E04_89 : Prop :=
  E04_89_c1 ∧ E04_89_c2 ∧ E04_89_c3 ∧ E04_89_c4

theorem E04_89_holds : E04_89 := by
  unfold E04_89
  exact ⟨(by unfold E04_89_c1; exact @Lex.CriminalGeneral.EasyRescue.noDuty_not_justified), (by unfold E04_89_c2; exact @Lex.CriminalGeneral.EasyRescue.superior), (by unfold E04_89_c3; exact @Lex.CriminalGeneral.costly_duty_not_strict), (by unfold E04_89_c4; exact @Lex.Obligations.easy_rescue)⟩

def E04_90_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (cap : W.Being → Prop) (b : W.Being), cap b → ∀ (wL wC : C.State → W.Being → ℝ), Lex.HybridRisk.ex C wC b ≤ Lex.HybridRisk.ex C wL b → (∀ (s : C.State) (a : W.Being), a ≠ b → wC s a ≤ wL s a) → Lex.HybridRisk.PrefersH C cap wL wC

def E04_90_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (cap : W.Being → Prop) (b : W.Being), cap b → ∀ (wL wC : C.State → W.Being → ℝ), Lex.HybridRisk.ex C wC b < Lex.HybridRisk.ex C wL b → (∀ (s : C.State) (a : W.Being), a ≠ b → wC s a ≤ wL s a) → Lex.HybridRisk.SuperiorH C cap wL wC

def E04_90_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (cap : W.Being → Prop), (∀ (b : W.Being), cap b) → ∀ (b₀ : W.Being) (wL wC : C.State → W.Being → ℝ) (m ρ Δ D r : ℝ), (∀ (a : W.Being), Lex.HybridRisk.ex C wC a = m) → (∀ (a : W.Being), Lex.HybridRisk.ex C wL a = m + ρ * (Δ - D) + r) → (Lex.HybridRisk.PrefersH C cap wL wC ↔ ρ * D ≤ ρ * Δ + r)

def E04_90_c4 : Prop :=
  ∀ (uR uD Δ D : ℝ), (∀ (φ : ℝ → ℝ), Lex.Chooser φ → φ uR + φ uD ≤ φ (uR + Δ) + φ (uD - D)) ↔ Min.min uR uD ≤ Min.min (uR + Δ) (uD - D) ∧ D ≤ Δ

def E04_90_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (z : W.Liberty), ¬C.free l b z → lift l b z ∈ C.feasible → Lex.Lineages.ProtectsNoOne C compt l (lift l b z) b → ¬C.WeighedFreedomStrict compt lift l ∧ ¬C.ExAnteFreedomStrict compt lift l

def E04_90_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (z : W.Liberty), ¬C.free l b z → lift l b z ∈ C.feasible → Lex.Lineages.ProtectsNoOne C compt l (lift l b z) b → ¬C.WeighedFreedomStrict compt lift l ∧ ¬C.ExAnteFreedomStrict compt lift l

def E04_90 : Prop :=
  E04_90_c1 ∧ E04_90_c2 ∧ E04_90_c3 ∧ E04_90_c4 ∧ E04_90_c5 ∧ E04_90_c6

theorem E04_90_holds : E04_90 := by
  unfold E04_90
  exact ⟨(by unfold E04_90_c1; exact @Lex.RankFree.refusal_prefersH), (by unfold E04_90_c2; exact @Lex.RankFree.refusal_superiorH), (by unfold E04_90_c3; exact @Lex.RankFree.refusal_alike_iff), (by unfold E04_90_c4; exact @Lex.RankFree.refusal_pair_iff), (by unfold E04_90_c5; exact @Lex.Obligations.forced_rescue_fails), (by unfold E04_90_c6; exact @Lex.Lineages.ban_fails)⟩

def E04_91_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (r v : W.Being) (lN lR : C.Law), Lex.Obligations.RewardedRescue C r v lN lR → lR ∈ C.feasible → ¬C.Justified lN

def E04_91_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (r v : W.Being) (lN lR : C.Law), Lex.Obligations.RewardedRescue C r v lN lR → C.Superior lR lN

def E04_91_c3 : Prop :=
  ∀ (π R c : ℝ), 0 < π → (Lex.Obligations.Attempts π R c ↔ c / π ≤ R)

def E04_91_c4 : Prop :=
  ∀ (π H c : ℝ), Lex.Obligations.Attempts π H c ↔ c ≤ π * H

def E04_91_c5 : Prop :=
  ∀ (π R c H : ℝ), 0 ≤ π → Lex.Obligations.Attempts π R c → R ≤ H → 0 ≤ π * R - c ∧ 0 ≤ π * (H - R)

def E04_91_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (r v : W.Being) (lN lE : C.Law) (e : C.State → ℝ), Lex.Obligations.Reimbursement C r v lN lE e → v ≠ r → C.chance v = C.chance r → C.Superior lE lN

def E04_91_fix : Prop :=
  E04_91_c1 ∧ E04_91_c2 ∧ E04_91_c3 ∧ E04_91_c4 ∧ E04_91_c5 ∧ E04_91_c6

theorem E04_91_fix_holds : E04_91_fix := by
  unfold E04_91_fix
  exact ⟨(by unfold E04_91_c1; exact @Lex.Obligations.RewardedRescue.not_justified), (by unfold E04_91_c2; exact @Lex.Obligations.RewardedRescue.superior), (by unfold E04_91_c3; exact @Lex.Obligations.attempts_iff), (by unfold E04_91_c4; exact @Lex.Obligations.value_reward_efficient), (by unfold E04_91_c5; exact @Lex.Obligations.reward_both_gain), (by unfold E04_91_c6; exact @Lex.Obligations.Reimbursement.superior)⟩

def E04_91 : Prop :=
  E04_91_fix ∧ NotDerived "rejected for every chooser, strictly, with no hypothesis on chances (the reward)"

def E04_91_gap : Prop := NotDerived "rejected for every chooser, strictly, with no hypothesis on chances (the reward)"

def E04_92_c1 : Prop :=
  ∀ (π c Hp He : ℝ), π * Hp < c → c ≤ π * (Hp + He) → ¬Lex.Obligations.Attempts π Hp c ∧ Lex.Obligations.Attempts π (Hp + He) c

def E04_92_c2 : Prop :=
  ∀ (π R c Hp He : ℝ), 0 ≤ π → Lex.Obligations.Attempts π R c → R ≤ Hp + He → 0 ≤ π * R - c ∧ 0 ≤ π * (Hp + He - R)

def E04_92_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (r v : W.Being) (lN lR : C.Law), Lex.Obligations.RewardedRescue C r v lN lR → lR ∈ C.feasible → ¬C.Justified lN

def E04_92_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (r v : W.Being) (lN lR : C.Law), Lex.Obligations.RewardedRescue C r v lN lR → C.Superior lR lN

def E04_92 : Prop :=
  E04_92_c1 ∧ E04_92_c2 ∧ E04_92_c3 ∧ E04_92_c4

theorem E04_92_holds : E04_92 := by
  unfold E04_92
  exact ⟨(by unfold E04_92_c1; exact @Lex.Transport.propertyOnly_underinduces), (by unfold E04_92_c2; exact @Lex.Transport.envReward_both_gain), (by unfold E04_92_c3; exact @Lex.Transport.envSalvage_not_justified), (by unfold E04_92_c4; exact @Lex.Obligations.RewardedRescue.superior)⟩

def E04_93_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lN : C.Law) (d : W.Being) (κ : C.State → ℝ), C.Saving lS lN d κ → lN ∈ C.feasible → ¬C.Justified lS

def E04_93_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lam : ℝ) (lS lN : C.Law) (κ L : C.State → ℝ), C.Costlier G lS lN κ → C.CostlyTransfers G lam → 1 ≤ lam → lN ∈ C.feasible → (∀ (s : C.State), C.lossOf G lS lN s ≤ L s) → (∀ (s : C.State), (lam - 1) * L s ≤ κ s) → (∃ s, (lam - 1) * L s < κ s) → ¬C.Justified lS

def E04_93_c3 : Prop :=
  ∀ (p ρ ρ' : ℝ), p < 1 → 1 - ((1 - p) * (1 + Lex.Insolvency.breakEven p ρ) + p * ρ') = p * (ρ - ρ')

def E04_93_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (a a' : C.Action) (p g : ℝ), W.actor b → C.selfish s b → C.Choice l s b a a' p g → 0 < g → C.act l s b ≠ a'

def E04_93_c5 : Prop :=
  ∀ (n F f σ : ℝ), F + n * f < n * σ ↔ F < n * (σ - f)

def E04_93_c6 : Prop :=
  ∀ (p ρ ρ' : ℝ), 0 < p → p < 1 → ρ' < ρ → (1 - p) * (1 + Lex.Insolvency.breakEven p ρ) + p * ρ' < 1

def E04_93_c7 : Prop :=
  ∀ (p ρ' : ℝ), p < 1 → (1 - p) * (1 + Lex.Insolvency.breakEven p ρ') + p * ρ' = 1

def E04_93_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lR : C.Law) (d : W.Being) (κ : C.State → ℝ), C.Saving lS lR d κ → lR ∈ C.feasible → ¬C.Justified lS

def E04_93_fix : Prop :=
  E04_93_c1 ∧ E04_93_c2 ∧ E04_93_c3 ∧ E04_93_c4 ∧ E04_93_c5 ∧ E04_93_c6 ∧ E04_93_c7 ∧ E04_93_c8

theorem E04_93_fix_holds : E04_93_fix := by
  unfold E04_93_fix
  exact ⟨(by unfold E04_93_c1; exact @Lex.CommercialFinance.secretLien_not_justified), (by unfold E04_93_c2; exact @Lex.Migrate.CommercialFinanceW.hiddenLien_not_justified_reach), (by unfold E04_93_c3; exact @Lex.CommercialFinance.secret_lien_transfer), (by unfold E04_93_c4; exact @Lex.CommercialFinance.selfish_double_pledges), (by unfold E04_93_c5; exact @Lex.CommercialFinance.register_cheaper_iff), (by unfold E04_93_c6; exact @Lex.Insolvency.secret_lien_loss), (by unfold E04_93_c7; exact @Lex.Insolvency.notice_restores), (by unfold E04_93_c8; exact @Lex.Transport.secretMaritimeLien_not_justified)⟩

def E04_93 : Prop :=
  E04_93_fix ∧ NotDerived "the rejection holds state by state: only where"

def E04_93_gap : Prop := NotDerived "the rejection holds state by state: only where"

def E04_94_c1 : Prop :=
  ∀ (w cs cj : ℝ), w ≤ 1 → cs ≤ cj → Lex.CommercialFinance.objectionCost w cs cj ≤ cj

def E04_94_c2 : Prop :=
  ∀ (w cs cj : ℝ), w < 1 → cs < cj → Lex.CommercialFinance.objectionCost w cs cj < cj

def E04_94_c3 : Prop :=
  ∀ (w cs cj H : ℝ), 0 ≤ w → cj - cs ≤ H → Lex.CommercialFinance.objectionCost w cs cj ≤ Lex.CommercialFinance.selfHelpCost w cs H

def E04_94_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (a a' : C.Action) (p g : ℝ), W.actor b → C.selfish s b → C.Choice l s b a a' p g → 0 < g → C.act l s b ≠ a'

def E04_94_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (a a' : C.Action) (p δ k : ℝ), W.actor b → C.selfish s b → C.Choice l s b a a' p (δ - k) → δ < k → C.act l s b ≠ a

def E04_94 : Prop :=
  E04_94_c1 ∧ E04_94_c2 ∧ E04_94_c3 ∧ E04_94_c4 ∧ E04_94_c5

theorem E04_94_holds : E04_94 := by
  unfold E04_94
  exact ⟨(by unfold E04_94_c1; exact @Lex.CommercialFinance.objection_le_judicial), (by unfold E04_94_c2; exact @Lex.CommercialFinance.objection_lt_judicial), (by unfold E04_94_c3; exact @Lex.CommercialFinance.objection_le_selfHelp), (by unfold E04_94_c4; exact @Lex.CommercialFinance.selfish_objects), (by unfold E04_94_c5; exact @Lex.CommercialFinance.selfish_no_frivolous)⟩

def E04_95_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lR lS : C.Law) (G : Finset W.Being) (m : C.State → ℝ) (w0 : ℝ), Lex.Insolvency.Race C G lR lS m w0 → (∃ s, ∃ b ∈ G, C.welfare lR s b < m s) → lS ∈ C.feasible → ¬C.Justified lR

def E04_95_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lR lS : C.Law) (m : C.State → ℝ) (w0 : ℝ), Lex.Insolvency.Race C G lR lS m w0 → (∃ s, ∃ b ∈ G, C.welfare lR s b < m s) → lS ∈ C.feasible → ¬C.Justified lR

def E04_95_c3 : Prop :=
  ∀ (c π : ℝ), 0 < c → π < 1 → 0 < c - π * c

def E04_95_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (a a' : C.Action) (p c π : ℝ), W.actor b → C.selfish s b → C.Choice l s b a a' p (c - π * c) → 0 < c → π < 1 → C.act l s b ≠ a'

def E04_95_c5 : Prop :=
  ∀ (A c : ℝ), A - c + c = A

def E04_95 : Prop :=
  E04_95_c1 ∧ E04_95_c2 ∧ E04_95_c3 ∧ E04_95_c4 ∧ E04_95_c5

theorem E04_95_holds : E04_95 := by
  unfold E04_95
  exact ⟨(by unfold E04_95_c1; exact @Lex.CommercialFinance.preference_not_justified), (by unfold E04_95_c2; exact @Lex.Insolvency.Race.not_justified), (by unfold E04_95_c3; exact @Lex.CommercialFinance.grab_gain), (by unfold E04_95_c4; exact @Lex.CommercialFinance.selfish_grabs), (by unfold E04_95_c5; exact @Lex.CommercialFinance.newValue_neutral)⟩

def E04_96_c1 : Prop :=
  ∀ (c d π : ℝ), 0 < c → c ≤ d → π < 1 → π * c < Min.min c d

def E04_96_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lN : C.Law) (d : W.Being) (κ : C.State → ℝ), C.Saving lS lN d κ → lN ∈ C.feasible → ¬C.Justified lS

def E04_96_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lam : ℝ) (lS lN : C.Law) (κ L : C.State → ℝ), C.Costlier G lS lN κ → C.CostlyTransfers G lam → 1 ≤ lam → lN ∈ C.feasible → (∀ (s : C.State), C.lossOf G lS lN s ≤ L s) → (∀ (s : C.State), (lam - 1) * L s ≤ κ s) → (∃ s, (lam - 1) * L s < κ s) → ¬C.Justified lS

def E04_96_fix : Prop :=
  E04_96_c1 ∧ E04_96_c2 ∧ E04_96_c3

theorem E04_96_fix_holds : E04_96_fix := by
  unfold E04_96_fix
  exact ⟨(by unfold E04_96_c1; exact @Lex.CommercialFinance.setoff_priority), (by unfold E04_96_c2; exact @Lex.CommercialFinance.secretLien_not_justified), (by unfold E04_96_c3; exact @Lex.Migrate.CommercialFinanceW.hiddenLien_not_justified_reach)⟩

def E04_96 : Prop :=
  E04_96_fix ∧ NotDerived "the rejection holds state by state: only where"

def E04_96_gap : Prop := NotDerived "the rejection holds state by state: only where"

def E04_97_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lK lV : C.Law) (d : W.Being) (κ : C.State → ℝ), C.Saving lK lV d κ → lV ∈ C.feasible → ¬C.Justified lK

def E04_97 : Prop :=
  E04_97_c1

theorem E04_97_holds : E04_97 := by
  unfold E04_97
  exact (by unfold E04_97_c1; exact @Lex.CommercialFinance.antiAssign_not_justified)

def E04_98_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lam : ℝ) (lD lA : C.Law) (κ L : C.State → ℝ), C.Costlier G lD lA κ → C.CostlyTransfers G lam → 1 ≤ lam → lA ∈ C.feasible → (∀ (s : C.State), C.lossOf G lD lA s ≤ L s) → (∀ (s : C.State), (lam - 1) * L s ≤ κ s) → (∃ s, (lam - 1) * L s < κ s) → ¬C.Justified lD

def E04_98_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (a a' : C.Action) (p g : ℝ), W.actor b → C.selfish s b → C.Choice l s b a a' p g → 0 < g → C.act l s b ≠ a'

def E04_98_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (file stay : C.Action) (p d κ : ℝ), W.actor b → C.selfish s b → C.Choice l s b file stay p (d - κ) → κ < d → C.act l s b ≠ stay

def E04_98_fix : Prop :=
  E04_98_c1 ∧ E04_98_c2 ∧ E04_98_c3

theorem E04_98_fix_holds : E04_98_fix := by
  unfold E04_98_fix
  exact ⟨(by unfold E04_98_c1; exact @Lex.Migrate.CommercialFinanceW.uptier_not_justified_reach), (by unfold E04_98_c2; exact @Lex.CommercialFinance.selfish_joins_uptier), (by unfold E04_98_c3; exact @Lex.Insolvency.selfish_shops)⟩

def E04_98 : Prop :=
  E04_98_fix ∧ NotDerived "the rejection holds state by state: only where"

def E04_98_gap : Prop := NotDerived "the rejection holds state by state: only where"

def E04_99_c1 : Prop :=
  ∀ (A S δ : ℝ), 0 < δ → A ≤ S → Min.min (A - δ) S < Min.min A S

def E04_99_c2 : Prop :=
  ∀ (A S δ : ℝ), Min.min (A - δ + δ) S = Min.min A S

def E04_99 : Prop :=
  E04_99_c1 ∧ E04_99_c2

theorem E04_99_holds : E04_99 := by
  unfold E04_99
  exact ⟨(by unfold E04_99_c1; exact @Lex.CommercialFinance.unprotected_stay_loss), (by unfold E04_99_c2; exact @Lex.CommercialFinance.protected_stay_keeps)⟩

def E04_100_c1 : Prop :=
  ∀ (V D : ℝ), D < V → Min.min V D < V

def E04_100_c2 : Prop :=
  ∀ (D Pl Ph : ℝ), D ≤ Pl → Pl ≤ Ph → Min.min Pl D = Min.min Ph D

def E04_100_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (a a' : C.Action) (p g : ℝ), W.actor b → C.selfish s b → C.Choice l s b a a' p g → 0 < g → C.act l s b ≠ a'

def E04_100_c4 : Prop :=
  ∀ (D Pl Ph eh el : ℝ), eh - el < Ph - Pl → Pl - (Ph - D) - el < D - eh

def E04_100 : Prop :=
  E04_100_c1 ∧ E04_100_c2 ∧ E04_100_c3 ∧ E04_100_c4

theorem E04_100_holds : E04_100 := by
  unfold E04_100
  exact ⟨(by unfold E04_100_c1; exact @Lex.CommercialFinance.strictForeclosure_gain), (by unfold E04_100_c2; exact @Lex.CommercialFinance.creditor_indifferent), (by unfold E04_100_c3; exact @Lex.CommercialFinance.selfish_undersells), (by unfold E04_100_c4; exact @Lex.CommercialFinance.marketValue_sells_well)⟩

def E04_101_c1 : Prop :=
  ∀ (c c' q : ℝ), c < c' → c < q → Lex.CommercialFinance.bearerCost c q < Lex.CommercialFinance.bearerCost c' q

def E04_101_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (l l' : C.Law) (κ : C.State → ℝ), C.Costlier G l l' κ → C.BoundedTransfers G → l' ∈ C.feasible → ¬C.Justified l

def E04_101 : Prop :=
  E04_101_c1 ∧ E04_101_c2

theorem E04_101_holds : E04_101 := by
  unfold E04_101
  exact ⟨(by unfold E04_101_c1; exact @Lex.CommercialFinance.loss_to_cheaper_avoider), (by unfold E04_101_c2; exact @Lex.Contract.Costlier.not_justified_bt)⟩

def E04_102_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (X : Type) (c q : X → ℝ) (h : ℝ) (xA xs : X) (G : Finset W.Being) (lP lC : C.Law) (base : W.Being → ℝ), Lex.Corporations.EfficientCare c q h xs → ¬Lex.Corporations.EfficientCare c q h xA → Lex.Corporations.Reciprocal C G lP base (Lex.Corporations.socialCost c q h xA) → Lex.Corporations.Insured C G lC base (Lex.Corporations.socialCost c q h xs) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lC s b = C.welfare lP s b) → ∀ (b0 : W.Being), b0 ∈ G → C.states.Nonempty → lC ∈ C.feasible → C.Superior lC lP ∧ ¬C.Justified lP

def E04_102_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (base : W.Being → ℝ) (X : Type) (c q : X → ℝ) (h : ℝ) (xA xs : X), Lex.Corporations.EfficientCare c q h xs → ¬Lex.Corporations.EfficientCare c q h xA → ∀ (lL lM : C.Law), Lex.Corporations.Reciprocal C G lL base (Lex.Corporations.socialCost c q h xA) → Lex.Corporations.Insured C G lM base (Lex.Corporations.socialCost c q h xs) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lM s b = C.welfare lL s b) → ∀ (b0 : W.Being), b0 ∈ G → C.states.Nonempty → lM ∈ C.feasible → C.Superior lM lL ∧ ¬C.Justified lL

def E04_102_c3 : Prop :=
  ∀ (A S : ℝ), 0 < A → 0 < S → Max.max (A - S) 0 < A

def E04_102_c4 : Prop :=
  ∀ (X : Type) (c q : X → ℝ) (h A S : ℝ), Max.max (A - S) 0 < h → ∀ (xA xs : X), Lex.Minimizes (Lex.Corporations.cappedCost c q h (Max.max (A - S) 0)) xA → Lex.Corporations.EfficientCare c q h xs → q xs ≤ q xA

def E04_102_c5 : Prop :=
  ∀ (X : Type) (c q : X → ℝ) (h A : ℝ), h ≤ A → ∀ (x : X), Lex.Minimizes (Lex.Corporations.cappedCost c q h A) x ↔ Lex.Corporations.EfficientCare c q h x

def E04_102_c6 : Prop := type_of% @Lex.Insolvency.priority_transfer

def E04_102 : Prop :=
  E04_102_c1 ∧ E04_102_c2 ∧ E04_102_c3 ∧ E04_102_c4 ∧ E04_102_c5 ∧ E04_102_c6

theorem E04_102_holds : E04_102 := by
  unfold E04_102
  exact ⟨(by unfold E04_102_c1; exact @Lex.Insolvency.fullPriority_not_justified), (by unfold E04_102_c2; exact @Lex.Corporations.tortShield_not_justified), (by unfold E04_102_c3; exact @Lex.Insolvency.secured_shrinks_reach), (by unfold E04_102_c4; exact @Lex.Insolvency.fullPriority_underdeters), (by unfold E04_102_c5; exact @Lex.Insolvency.carveout_deters), (by unfold E04_102_c6; exact @Lex.Insolvency.priority_transfer)⟩

def E04_103_c1 : Prop :=
  ∀ (Vs D θ Vh : ℝ), Vs ≤ D → 0 < θ → D < Vh → Lex.Insolvency.eqSafe Vs D < Lex.Insolvency.eqGamble θ Vh D

def E04_103_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (k : W.Being) (gamble safe : C.Action) (Vs D θ Vh : ℝ), W.actor k → C.selfish s k → C.Choice l s k gamble safe (Lex.Insolvency.eqSafe Vs D) (Lex.Insolvency.eqGamble θ Vh D - Lex.Insolvency.eqSafe Vs D) → Vs ≤ D → 0 < θ → D < Vh → C.act l s k ≠ safe

def E04_103_c3 : Prop :=
  ∀ (Vs D θ Vh : ℝ), Vs ≤ D → 0 ≤ θ → θ * Vh < Vs → Lex.Insolvency.crGamble θ Vh D < Lex.Insolvency.crSafe Vs D

def E04_103_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (k : W.Being) (gamble safe : C.Action) (Vs D θ Vh : ℝ), W.actor k → C.selfish s k → C.Choice l s k gamble safe (Lex.Insolvency.crSafe Vs D) (Lex.Insolvency.crGamble θ Vh D - Lex.Insolvency.crSafe Vs D) → Vs ≤ D → 0 ≤ θ → θ * Vh < Vs → C.act l s k ≠ gamble

def E04_103_c5 : Prop :=
  ∀ (g q f D : ℝ), 0 < D → ((∀ (d : ℝ), 0 ≤ d → d ≤ D → Lex.Corporations.divert g q f d ≤ Lex.Corporations.divert g q f 0) ↔ g ≤ q * (1 + f))

def E04_103_fix : Prop :=
  E04_103_c1 ∧ E04_103_c2 ∧ E04_103_c3 ∧ E04_103_c4 ∧ E04_103_c5

theorem E04_103_fix_holds : E04_103_fix := by
  unfold E04_103_fix
  exact ⟨(by unfold E04_103_c1; exact @Lex.Insolvency.gamble_for_resurrection), (by unfold E04_103_c2; exact @Lex.Insolvency.selfish_gambles), (by unfold E04_103_c3; exact @Lex.Insolvency.creditors_choose_safe), (by unfold E04_103_c4; exact @Lex.Insolvency.trustee_safe), (by unfold E04_103_c5; exact @Lex.QuickWins.delay_deterred_iff)⟩

def E04_103 : Prop :=
  E04_103_fix ∧ NotDerived "the rejection holds only below λ* = 1 + (premium saved)/(payments moved)"

def E04_103_gap : Prop := NotDerived "the rejection holds only below λ* = 1 + (premium saved)/(payments moved)"

def E04_104_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (l l' : C.Law), C.Waste G l l' → C.BoundedTransfers G → l' ∈ C.feasible → ¬C.Justified l

def E04_104_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (file stay : C.Action) (p d κ : ℝ), W.actor b → C.selfish s b → C.Choice l s b file stay p (d - κ) → κ < d → C.act l s b ≠ stay

def E04_104_c3 : Prop :=
  ∀ (p ρ ρ' : ℝ), 0 < p → p < 1 → ρ' < ρ → Lex.Insolvency.breakEven p ρ < Lex.Insolvency.breakEven p ρ'

def E04_104_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (l l' : C.Law) (w0 : ℝ), C.Waste G l l' → (∀ b ∈ G, C.chance b = w0) → ∀ᶠ (T : ℕ) in Filter.atTop, C.value T id l < C.value T id l'

def E04_104_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (l l' : C.Law) (w0 : ℝ), C.Waste G l l' → (∀ b ∈ G, C.chance b = w0) → ¬C.Superior l l'

def E04_104_fix : Prop :=
  E04_104_c1 ∧ E04_104_c2 ∧ E04_104_c3 ∧ E04_104_c4 ∧ E04_104_c5

theorem E04_104_fix_holds : E04_104_fix := by
  unfold E04_104_fix
  exact ⟨(by unfold E04_104_c1; exact @Lex.Contract.Waste.not_justified_bt), (by unfold E04_104_c2; exact @Lex.Insolvency.selfish_shops), (by unfold E04_104_c3; exact @Lex.Insolvency.breakEven_lt), (by unfold E04_104_c4; exact @Lex.Contract.Waste.util_lt), (by unfold E04_104_c5; exact @Lex.Contract.Waste.not_superior)⟩

def E04_104 : Prop :=
  E04_104_fix ∧ NotDerived "rejected for every chooser where credit can be repriced"

def E04_104_gap : Prop := NotDerived "rejected for every chooser where credit can be repriced"

def E04_105_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (file stay : C.Action) (p d κ : ℝ), W.actor b → C.selfish s b → C.Choice l s b file stay p (d - κ) → κ < d → C.act l s b ≠ stay

def E04_105_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (l l' : C.Law) (w0 : ℝ), C.Waste G l l' → (∀ b ∈ G, C.chance b = w0) → ∀ᶠ (T : ℕ) in Filter.atTop, C.value T id l < C.value T id l'

def E04_105_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (l l' : C.Law) (w0 : ℝ), C.Waste G l l' → (∀ b ∈ G, C.chance b = w0) → ¬C.Superior l l'

def E04_105_fix : Prop :=
  E04_105_c1 ∧ E04_105_c2 ∧ E04_105_c3

theorem E04_105_fix_holds : E04_105_fix := by
  unfold E04_105_fix
  exact ⟨(by unfold E04_105_c1; exact @Lex.Insolvency.selfish_shops), (by unfold E04_105_c2; exact @Lex.Contract.Waste.util_lt), (by unfold E04_105_c3; exact @Lex.Contract.Waste.not_superior)⟩

def E04_105 : Prop :=
  E04_105_fix ∧ NotDerived "rejected for every chooser where credit can be repriced"

def E04_105_gap : Prop := NotDerived "rejected for every chooser where credit can be repriced"

def E04_106_c1 : Prop :=
  ∀ (V V' L : ℝ), L < V' ∧ V < L ∨ V' ≤ L ∧ L < V → (if L < V' then V else L) < Max.max V L

def E04_106_c2 : Prop :=
  ∀ (P L : ℝ), Lex.Insolvency.realized P L = Max.max P L

def E04_106_c3 : Prop :=
  ∀ (v x r : ℝ), Lex.Insolvency.spPay v x r ≤ Lex.Insolvency.spPay v v r

def E04_106_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (ex lapse : C.Action) (p V D : ℝ), W.actor b → C.selfish s b → C.Choice l s b ex lapse p (V - D) → D < V → C.act l s b ≠ lapse

def E04_106_fix : Prop :=
  E04_106_c1 ∧ E04_106_c2 ∧ E04_106_c3 ∧ E04_106_c4

theorem E04_106_fix_holds : E04_106_fix := by
  unfold E04_106_fix
  exact ⟨(by unfold E04_106_c1; exact @Lex.Insolvency.misvalued_loss), (by unfold E04_106_c2; exact @Lex.Insolvency.realized_eq), (by unfold E04_106_c3; exact @Lex.Insolvency.truthful_dominant), (by unfold E04_106_c4; exact @Lex.Insolvency.selfish_exercises)⟩

def E04_106 : Prop :=
  E04_106_fix ∧ NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_106_gap : Prop := NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_107_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (lN lD : C.Law) (b : W.Being) (z : W.Liberty), Lex.Insolvency.PerpetualDebt C bySurrender irreversible lN lD b z → ¬C.NoSurrenderEnforced bySurrender irreversible lN

def E04_107_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (lN lD : C.Law) (b : W.Being) (z : W.Liberty), Lex.Insolvency.PerpetualDebt C bySurrender irreversible lN lD b z → ∀ (L : Lex.Liberties C), lN ∉ C.PaternalismRules L bySurrender irreversible

def E04_107_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (I : Lex.Institutions C) (t : ℝ) (l : C.Law), l ∈ C.Order I t bySurrender irreversible → (C.PaternalismRules I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty → C.NoSurrenderEnforced bySurrender irreversible l

def E04_107_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Finset W.Being) (lN lD : C.Law) (t : W.Being → ℝ) (b₀ : W.Being) (s₀ : C.State), C.Cut D lN lD t → b₀ ∈ D → C.welfare lN s₀ b₀ < t b₀ → C.Superior lD lN

def E04_107 : Prop :=
  E04_107_c1 ∧ E04_107_c2 ∧ E04_107_c3 ∧ E04_107_c4

theorem E04_107_holds : E04_107 := by
  unfold E04_107
  exact ⟨(by unfold E04_107_c1; exact @Lex.Insolvency.PerpetualDebt.breaks_rule), (by unfold E04_107_c2; exact @Lex.Insolvency.PerpetualDebt.not_in_rules), (by unfold E04_107_c3; exact @Lex.Insolvency.discharge_required), (by unfold E04_107_c4; exact @Lex.Insolvency.discharge_superior)⟩

def E04_109_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (P : Finset W.Being) (l l' : C.Law), C.Harmless D P l l' → l' ∈ C.feasible → ¬C.Justified l

def E04_109_c2 : Prop :=
  Lex.Family.Small.accM.Harmless Lex.Family.Small.accD {0, 2} Bool.false Bool.true ∧ ¬Lex.Family.Small.accM.Justified Bool.false ∧ Lex.Family.Small.accM.Justified Bool.true ∧ ¬Lex.Family.Small.accM.WeighedFreedomStrict (fun x x_1 => True) (fun x x_1 x_2 => Bool.true) Bool.false

def E04_109_c3 : Prop :=
  Lex.Family.Small.adM.Harmless Lex.Family.Small.adM.noDisapproval {2, 3} Bool.false Bool.true ∧ ¬Lex.Family.Small.adM.Justified Bool.false ∧ ¬Lex.Family.Small.suM.Justified Bool.false ∧ Lex.Family.Small.aiM.Superior Bool.true Bool.false

def E04_109 : Prop :=
  E04_109_c1 ∧ E04_109_c2 ∧ E04_109_c3

theorem E04_109_holds : E04_109 := by
  unfold E04_109
  exact ⟨(by unfold E04_109_c1; exact @Lex.Contract.Harmless.not_justified), (by unfold E04_109_c2; exact @Lex.Family.Small.access_world), (by unfold E04_109_c3; exact @Lex.Family.Small.guardianship_world)⟩

def E04_110_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) (inst : DecidableEq W.Being) (x y : W.Being) (lM lU : C.Law) (L : C.State → ℝ), Lex.Family.DivorceRules C x y lM lU → x ≠ y → C.CostlyTransfers {x, y} lam → 1 ≤ lam → lU ∈ C.feasible → (∀ (s : C.State), C.lossOf {x, y} lM lU s ≤ L s) → (∀ (s : C.State), (lam - 1) * L s ≤ C.welfare lU s x + C.welfare lU s y - (C.welfare lM s x + C.welfare lM s y)) → (∃ s, (lam - 1) * L s < C.welfare lU s x + C.welfare lU s y - (C.welfare lM s x + C.welfare lM s y)) → ¬C.Justified lM

def E04_110_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (lM lU : C.Law), Lex.Family.DivorceRules C x y lM lU → x ≠ y → C.chance x = C.chance y → ¬C.Superior lM lU

def E04_110_c3 : Prop :=
  ∀ (u₁ u₂ o₁ o₂ μ : ℝ), o₁ + o₂ ≤ u₁ + u₂ + μ → ¬∃ τ, u₁ < o₁ - τ ∧ u₂ + μ < o₂ + τ

def E04_110_c4 : Prop :=
  ∀ (u₁ u₂ o₁ o₂ : ℝ), (u₁ < o₁ - (u₂ - o₂) ↔ u₁ + u₂ < o₁ + o₂) ∧ o₂ + (u₂ - o₂) = u₂

def E04_110_c5 : Prop :=
  ∀ (u₁ u₂ o₁ o₂ : ℝ), (Lex.Family.MutualDivorce u₁ u₂ o₁ o₂ ↔ u₁ + u₂ < o₁ + o₂) ∧ (Lex.Family.UnilateralDivorce u₁ u₂ o₁ o₂ ↔ u₁ + u₂ < o₁ + o₂)

def E04_110_c6 : Prop :=
  Lex.Family.DivorceRules Lex.Family.Small.dvM 0 1 Bool.false Bool.true ∧ Lex.Family.Small.dvM.Justified Bool.false ∧ Lex.Family.Small.dvM.Justified Bool.true

def E04_110_c7 : Prop :=
  (Lex.CounterCivil.M Lex.CounterCivil.unBase).Transfers {0, 1} ∧ (∀ (τ : Fin 3 → ℝ), ¬(Lex.CounterCivil.M Lex.CounterCivil.unBase).Superior (Bool.false, τ) (Bool.true, 0)) ∧ (Lex.CounterCivil.M Lex.CounterCivil.unBase).welfare (Bool.false, 0) 2 0 + (Lex.CounterCivil.M Lex.CounterCivil.unBase).welfare (Bool.false, 0) 2 1 < (Lex.CounterCivil.M Lex.CounterCivil.unBase).welfare (Bool.true, 0) 2 0 + (Lex.CounterCivil.M Lex.CounterCivil.unBase).welfare (Bool.true, 0) 2 1 ∧ Lex.BadMinority (Lex.CounterCivil.M Lex.CounterCivil.unBase)

def E04_110_fix : Prop :=
  E04_110_c1 ∧ E04_110_c2 ∧ E04_110_c3 ∧ E04_110_c4 ∧ E04_110_c5 ∧ E04_110_c6 ∧ E04_110_c7

theorem E04_110_fix_holds : E04_110_fix := by
  unfold E04_110_fix
  exact ⟨(by unfold E04_110_c1; exact @Lex.Migrate.FamilyW.DivorceRules.not_justified_reach), (by unfold E04_110_c2; exact @Lex.Family.DivorceRules.not_superior), (by unfold E04_110_c3; exact @Lex.Family.mutual_holdout), (by unfold E04_110_c4; exact @Lex.Family.unilateral_compensated), (by unfold E04_110_c5; exact @Lex.Family.peters), (by unfold E04_110_c6; exact @Lex.Family.Small.divorce_world), (by unfold E04_110_c7; exact @Lex.CounterCivil.union_model)⟩

def E04_110 : Prop :=
  E04_110_fix ∧ NotDerived "the rejection holds state by state: only where"

def E04_110_gap : Prop := NotDerived "the rejection holds state by state: only where"

def E04_111_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (x y : W.Being) (v p : ℝ) (cost : C.State → ℝ) (z : W.Liberty) (lS lD : C.Law), Lex.Contracts.Surrender C x y v p cost z lS lD → x ≠ y → W.actor x → (∀ (s : C.State), C.bad s x → v < cost s) → lD ∈ C.feasible → bySurrender lS y z → irreversible lS y z → (∀ (b : W.Being) (w : W.Liberty), bySurrender lD b w → ¬irreversible lD b w) → ¬C.Justified lS ∧ ¬C.NoSurrenderEnforced bySurrender irreversible lS ∧ C.NoSurrenderEnforced bySurrender irreversible lD ∧ ∀ (b : W.Being) (w : W.Liberty), C.free lS b w → C.free lD b w

def E04_111_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (v p : ℝ) (cost : C.State → ℝ) (z : W.Liberty) (lS lD : C.Law), Lex.Contracts.Surrender C x y v p cost z lS lD → x ≠ y → W.actor x → (∀ (s : C.State), C.bad s x → v < cost s) → lD ∈ C.feasible → ¬C.Justified lS

def E04_111_c3 : Prop :=
  Lex.Contracts.Surrender Lex.Family.Small.bM 1 0 4 3 Lex.Family.Small.bCost () Bool.false Bool.true ∧ ¬Lex.Family.Small.bM.Justified Bool.false ∧ ¬Lex.Family.Small.bM.NoSurrenderEnforced Lex.Family.Small.bBy Lex.Family.Small.bBy Bool.false ∧ Lex.Family.Small.bM.NoSurrenderEnforced Lex.Family.Small.bBy Lex.Family.Small.bBy Bool.true

def E04_111 : Prop :=
  E04_111_c1 ∧ E04_111_c2 ∧ E04_111_c3

theorem E04_111_holds : E04_111 := by
  unfold E04_111
  exact ⟨(by unfold E04_111_c1; exact @Lex.Family.no_barred_exit), (by unfold E04_111_c2; exact @Lex.Contracts.Surrender.not_justified), (by unfold E04_111_c3; exact @Lex.Family.Small.barred_world)⟩

def E04_112_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lL : C.Law) (x y : W.Being) (τ : ℝ) (wage : C.State → ℝ), (∀ (s : C.State), C.welfare lL s x - C.welfare lS s x = τ ^ 2 * wage s ^ 2 / 2) → (∀ (s : C.State), C.welfare lS s y ≤ C.welfare lL s y) → (∀ (s : C.State) (b : W.Being), b ≠ x → b ≠ y → C.welfare lS s b ≤ C.welfare lL s b) → τ ≠ 0 → (∃ s, wage s ≠ 0) → lL ∈ C.feasible → ¬C.Justified lS

def E04_112_c2 : Prop :=
  ∀ (w τ : ℝ), τ ≠ 0 → w ≠ 0 → (∀ (e : ℝ), (1 - τ) * w * e - e ^ 2 / 2 ≤ (1 - τ) ^ 2 * w ^ 2 / 2) ∧ (1 - τ) * w * ((1 - τ) * w) - ((1 - τ) * w) ^ 2 / 2 = (1 - τ) ^ 2 * w ^ 2 / 2 ∧ (∀ (e : ℝ), w * e - e ^ 2 / 2 ≤ w ^ 2 / 2) ∧ w ^ 2 / 2 - τ * (1 - τ) * w ^ 2 - (1 - τ) ^ 2 * w ^ 2 / 2 = τ ^ 2 * w ^ 2 / 2 ∧ 0 < τ ^ 2 * w ^ 2 / 2

def E04_112_c3 : Prop :=
  ∀ (q R : ℝ), 0 < q → q ≤ 1 → 0 < R → ∃ k, 0 < k ∧ k < R ∧ (1 - q) * R - k < 0 ∧ 0 < R - k

def E04_112_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) (inst : DecidableEq W.Being) (lN lC : C.Law) (x y : W.Being) (gain L : C.State → ℝ), x ≠ y → C.CostlyTransfers {x, y} lam → 1 ≤ lam → lC ∈ C.feasible → (∀ (s : C.State), C.welfare lC s x + C.welfare lC s y = C.welfare lN s x + C.welfare lN s y + gain s) → (∀ (s : C.State) (b : W.Being), b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lC s b) → (∀ (s : C.State), C.lossOf {x, y} lN lC s ≤ L s) → (∀ (s : C.State), (lam - 1) * L s ≤ gain s) → (∃ s, (lam - 1) * L s < gain s) → ¬C.Justified lN

def E04_112_c5 : Prop :=
  (Lex.CounterCivil.M Lex.CounterCivil.unBase).Transfers {0, 1} ∧ (∀ (τ : Fin 3 → ℝ), ¬(Lex.CounterCivil.M Lex.CounterCivil.unBase).Superior (Bool.false, τ) (Bool.true, 0)) ∧ (Lex.CounterCivil.M Lex.CounterCivil.unBase).welfare (Bool.false, 0) 2 0 + (Lex.CounterCivil.M Lex.CounterCivil.unBase).welfare (Bool.false, 0) 2 1 < (Lex.CounterCivil.M Lex.CounterCivil.unBase).welfare (Bool.true, 0) 2 0 + (Lex.CounterCivil.M Lex.CounterCivil.unBase).welfare (Bool.true, 0) 2 1 ∧ Lex.BadMinority (Lex.CounterCivil.M Lex.CounterCivil.unBase)

def E04_112_fix : Prop :=
  E04_112_c1 ∧ E04_112_c2 ∧ E04_112_c3 ∧ E04_112_c4 ∧ E04_112_c5

theorem E04_112_fix_holds : E04_112_fix := by
  unfold E04_112_fix
  exact ⟨(by unfold E04_112_c1; exact @Lex.Family.maintenance_lumpSum), (by unfold E04_112_c2; exact @Lex.Family.lumpSum), (by unfold E04_112_c3; exact @Lex.Family.cohen), (by unfold E04_112_c4; exact @Lex.Migrate.FamilyW.compensation_required_reach), (by unfold E04_112_c5; exact @Lex.CounterCivil.union_model)⟩

def E04_112 : Prop :=
  E04_112_fix ∧ NotDerived "the rejection holds state by state: only where"

def E04_112_gap : Prop := NotDerived "the rejection holds state by state: only where"

def E04_113_c1 : Prop :=
  ∀ (q R : ℝ), 0 < q → q ≤ 1 → 0 < R → ∃ k, 0 < k ∧ k < R ∧ (1 - q) * R - k < 0 ∧ 0 < R - k

def E04_113 : Prop :=
  E04_113_c1

theorem E04_113_holds : E04_113 := by
  unfold E04_113
  exact (by unfold E04_113_c1; exact @Lex.Family.cohen)

def E04_114_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) (inst : DecidableEq W.Being) (lO lD : C.Law) (x y : W.Being) (gain L : C.State → ℝ), x ≠ y → C.CostlyTransfers {x, y} lam → 1 ≤ lam → lD ∈ C.feasible → (∀ (s : C.State), C.welfare lD s x + C.welfare lD s y = C.welfare lO s x + C.welfare lO s y + gain s) → (∀ (s : C.State) (b : W.Being), b ≠ x → b ≠ y → C.welfare lO s b ≤ C.welfare lD s b) → (∀ (s : C.State), C.lossOf {x, y} lO lD s ≤ L s) → (∀ (s : C.State), (lam - 1) * L s ≤ gain s) → (∃ s, (lam - 1) * L s < gain s) → ¬C.Justified lO

def E04_114_c2 : Prop :=
  ∀ (c D₀ D₁ : ℝ), 0 < c → (-D₀ ≤ -(c + D₁) ↔ c + D₁ ≤ D₀) ∧ -c < 0

def E04_114_c3 : Prop :=
  ∀ (d₀ d₁ D₀ D₁ : ℝ), 0 ≤ d₀ - d₁ → 0 ≤ D₀ - D₁ → (∀ (c : ℝ), 0 ≤ c → (c + d₁ ≤ d₀ ↔ c + D₁ ≤ D₀)) → d₀ - d₁ = D₀ - D₁

def E04_114_fix : Prop :=
  E04_114_c1 ∧ E04_114_c2 ∧ E04_114_c3

theorem E04_114_fix_holds : E04_114_fix := by
  unfold E04_114_fix
  exact ⟨(by unfold E04_114_c1; exact @Lex.Migrate.FamilyW.decider_duty_reach), (by unfold E04_114_c2; exact @Lex.Family.care_choice), (by unfold E04_114_c3; exact @Lex.Family.duty_tracks_dependency)⟩

def E04_114 : Prop :=
  E04_114_fix ∧ NotDerived "the rejection holds state by state: only where"

def E04_114_gap : Prop := NotDerived "the rejection holds state by state: only where"

def E04_115_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (k t : W.Being) (lA lB : C.Law), Lex.Family.IncapableUnion C k t lA lB → W.actor k → lB ∈ C.feasible → ¬C.Justified lA

def E04_115_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lB : C.Law) (t : W.Being) (s₀ : C.State), lB ∈ C.feasible → C.suffering lB s₀ t < C.suffering lA s₀ t → ¬C.consents lA s₀ t → C.expWelfare lA t < C.expWelfare lB t → (∀ (b : W.Being), C.expSuffering lB b < C.expSuffering lA t) → ¬C.ProtectsExAnte lA

def E04_115_c3 : Prop :=
  Lex.Family.IncapableUnion (Lex.Family.Small.icM 0) 0 3 Bool.true Bool.false ∧ ¬(Lex.Family.Small.icM 0).Justified Bool.true ∧ (Lex.Family.Small.icM 10).Justified Bool.true ∧ (Lex.Family.Small.icM 10).Justified Bool.false ∧ ¬(Lex.Family.Small.icM 10).ProtectsExAnte Bool.true ∧ (Lex.Family.Small.icM 10).ProtectsExAnte Bool.false ∧ Bool.true ∉ (Lex.Family.Small.icM 10).cascadeSuffering ∧ Bool.false ∈ (Lex.Family.Small.icM 10).cascadeSuffering

def E04_115 : Prop :=
  E04_115_c1 ∧ E04_115_c2 ∧ E04_115_c3

theorem E04_115_holds : E04_115 := by
  unfold E04_115
  exact ⟨(by unfold E04_115_c1; exact @Lex.Family.IncapableUnion.not_justified), (by unfold E04_115_c2; exact @Lex.Contract.not_protectsExAnte_of_spared), (by unfold E04_115_c3; exact @Lex.Family.Small.incapable_world)⟩

def E04_116_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lB lS : C.Law) (y : W.Being), (∀ (s : C.State), C.welfare lB s y ≤ C.welfare lS s y) → (∃ s, C.welfare lB s y < C.welfare lS s y) → (∀ (s : C.State) (c : W.Being), c ≠ y → C.welfare lB s c ≤ C.welfare lS s c) → C.Harmless C.noDisapproval {y} lB lS

def E04_116_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (P : Finset W.Being) (l l' : C.Law), C.Harmless D P l l' → l' ∈ C.feasible → ¬C.Justified l

def E04_116_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (k t : W.Being) (lU lC : C.Law), C.GuardianCheck k t lU lC → W.actor k → C.Superior lC lU

def E04_116 : Prop :=
  E04_116_c1 ∧ E04_116_c2 ∧ E04_116_c3

theorem E04_116_holds : E04_116 := by
  unfold E04_116
  exact ⟨(by unfold E04_116_c1; exact @Lex.Family.supported_decision), (by unfold E04_116_c2; exact @Lex.Contract.Harmless.not_justified), (by unfold E04_116_c3; exact @Lex.Contract.GuardianCheck.superior)⟩

def E04_117_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (z : ℝ) (N : Lex.Population.NeverCreated C z) (lC lN : C.Law) (b : W.Being), lN ∈ C.feasible → ¬N.created lN b → (∀ (s : C.State), C.welfare lC s b ≤ z) → (∃ s, C.welfare lC s b < z) → (∀ (s : C.State) (c : W.Being), c ≠ b → C.welfare lC s c ≤ C.welfare lN s c) → C.Superior lN lC ∧ ¬C.Justified lC

def E04_117_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (z t : ℝ) (N : Lex.Population.NeverCreated C z), t ≤ z → ∀ (lC lN : C.Law) (b : W.Being), lN ∈ C.feasible → ¬N.created lN b → (∀ (s : C.State), C.welfare lC s b < t) → (∀ (s : C.State) (c : W.Being), c ≠ b → C.welfare lC s c ≤ C.welfare lN s c) → ∀ (s₀ : C.State), ¬C.Justified lC

def E04_117 : Prop :=
  E04_117_c1 ∧ E04_117_c2

theorem E04_117_holds : E04_117 := by
  unfold E04_117
  exact ⟨(by unfold E04_117_c1; exact @Lex.Population.creation_below_rejected), (by unfold E04_117_c2; exact @Lex.Population.creation_below_floor_rejected)⟩

def E04_118_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam M : ℝ) (_inst : Nonempty C.State) (G : Finset W.Being) (lN lF : C.Law) (κ : C.State → ℝ) (d : ℝ), Lex.Succession.ForcedShare C G lN lF κ d → C.CostlyTransfers G lam → 1 ≤ lam → lN ∈ C.feasible → (∀ (s : C.State), C.lossOf G lF lN s ≤ M) → (lam - 1) * M < d → ¬C.Justified lF

def E04_118_c2 : Prop :=
  ∀ (f E a : ℝ), (1 - f) * E < E - a ↔ a < f * E

def E04_118_c3 : Prop :=
  ∀ (f E a : ℝ), 0 < a → (a < f * E → (1 - f) * E < E - a ∧ 0 < a) ∧ (f * E ≤ a → E - a ≤ (1 - f) * E)

def E04_118_c4 : Prop :=
  ∀ (f β β' : ℝ), 0 < f → β' < β → (1 - f) * β + f * β' < β

def E04_118_c5 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Succession.Models.wF2 fun x x_1 => 2).Justified Bool.true ∧ ¬(Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Succession.Models.wF2 fun x x_1 => 2).Superior Bool.true Bool.false

def E04_118_fix : Prop :=
  E04_118_c1 ∧ E04_118_c2 ∧ E04_118_c3 ∧ E04_118_c4 ∧ E04_118_c5

theorem E04_118_fix_holds : E04_118_fix := by
  unfold E04_118_fix
  exact ⟨(by unfold E04_118_c1; exact @Lex.Migrate.SuccessionW.ForcedShare.not_justified_reach), (by unfold E04_118_c2; exact @Lex.Succession.avoids_iff), (by unfold E04_118_c3; exact @Lex.Succession.forced_share_waste), (by unfold E04_118_c4; exact @Lex.Succession.forced_share_lowers_saving), (by unfold E04_118_c5; exact @Lex.Succession.Models.forcedShare_needs_transfers)⟩

def E04_118 : Prop :=
  E04_118_fix ∧ NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_118_gap : Prop := NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_119_c1 : Prop :=
  ∀ (e v : ℝ), e < 1 → 0 < v → e * v < v

def E04_119_c2 : Prop :=
  ∀ (k q D π F : ℝ), k < q * D + π * F ↔ 0 < q * D + π * F - k

def E04_119 : Prop :=
  E04_119_c1 ∧ E04_119_c2

theorem E04_119_holds : E04_119 := by
  unfold E04_119
  exact ⟨(by unfold E04_119_c1; exact @Lex.Succession.dispensing_beats_voiding), (by unfold E04_119_c2; exact @Lex.Succession.formality_pays_iff)⟩

def E04_120_c1 : Prop :=
  ∀ (p : ℕ), HAdd.hAdd (α := WithTop ℕ) ⊤ ↑p = ⊤

def E04_120_c2 : Prop :=
  ∀ (t₀ P : ℕ), LT.lt (α := WithTop ℕ) ↑(t₀ + P) ⊤

def E04_120 : Prop :=
  E04_120_c1 ∧ E04_120_c2

theorem E04_120_holds : E04_120 := by
  unfold E04_120
  exact ⟨(by unfold E04_120_c1; exact @Lex.Succession.lives_in_being_unbounded), (by unfold E04_120_c2; exact @Lex.Succession.fixed_period_bounded)⟩

def E04_121_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (lP lM : C.Law) (h : W.Being), lM ∈ C.feasible → D.Only lP lM h → (∀ (s : C.State), C.welfare lP s h ≤ C.welfare lM s h) → (∃ s, C.welfare lP s h < C.welfare lM s h) → ¬C.Justified lP

def E04_121_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (lP lM : C.Law) (h : W.Being), lM ∈ C.feasible → D.Only lP lM h → (∀ (s : C.State), C.welfare lP s h ≤ C.welfare lM s h) → (∃ s, C.welfare lP s h < C.welfare lM s h) → ¬C.Justified lP

def E04_121_c3 : Prop :=
  ∀ (v c : ℕ → ℝ) (c₀ : ℝ), 0 < c₀ → (∀ (t : ℕ), c₀ ≤ c t) → Filter.Tendsto v Filter.atTop (nhds 0) → ∃ T0, ∀ (N : ℕ), T0 < N → LT.lt (α := ℝ) (∑ t ∈ Finset.range N, (v t - c t)) (∑ t ∈ Finset.range (Min.min T0 N), (v t - c t))

def E04_121_c4 : Prop :=
  ∀ (v c : ℕ → ℝ) (T0 : ℕ), (∀ (t : ℕ), T0 ≤ t → c t ≤ v t) → ∀ (N : ℕ), LE.le (α := ℝ) (∑ t ∈ Finset.range (Min.min T0 N), (v t - c t)) (∑ t ∈ Finset.range N, (v t - c t))

def E04_121_c5 : Prop :=
  ∀ (v c : ℕ → ℝ) (T0 : ℕ), (∀ (t : ℕ), T0 ≤ t → v t ≤ c t) → ∀ (N t1 : ℕ), T0 ≤ t1 → t1 < N → v t1 < c t1 → LT.lt (α := ℝ) (∑ t ∈ Finset.range N, (v t - c t)) (∑ t ∈ Finset.range (Min.min T0 N), (v t - c t))

def E04_121 : Prop :=
  E04_121_c1 ∧ E04_121_c2 ∧ E04_121_c3 ∧ E04_121_c4 ∧ E04_121_c5

theorem E04_121_holds : E04_121 := by
  unfold E04_121
  exact ⟨(by unfold E04_121_c1; exact @Lex.Succession.lapsed_condition_not_justified), (by unfold E04_121_c2; exact @Lex.PropertyII.perpetual_not_justified), (by unfold E04_121_c3; exact @Lex.Succession.fading_interest_bound), (by unfold E04_121_c4; exact @Lex.Succession.protective_restriction_kept), (by unfold E04_121_c5; exact @Lex.PropertyII.terminate_at_lapse_gt)⟩

def E04_122_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (k t : W.Being) (lS lV : C.Law), Lex.Succession.ShieldHarm C k t lS lV → W.actor k → lV ∈ C.feasible → ¬C.Justified lS

def E04_122_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (k t : W.Being) (lS lV : C.Law), Lex.Succession.ShieldHarm C k t lS lV → W.actor k → C.Superior lV lS

def E04_122_c3 : Prop :=
  ∀ (H A S : ℝ), 0 ≤ S → Min.min H A ≤ Min.min H (A + S)

def E04_122_c4 : Prop :=
  ∀ (x π : ℝ), 0 < x → ¬x ≤ π * 0

def E04_122_c5 : Prop :=
  ∀ (r p ρ : ℝ), 0 < 1 - p + p * ρ → (1 + Lex.Succession.pricedRate r p ρ) * (1 - p + p * ρ) = 1 + r

def E04_122_c6 : Prop :=
  Lex.Succession.ShieldHarm (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Succession.Models.wSp fun x x_1 => 2) 1 2 Bool.false Bool.true ∧ ¬(Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Succession.Models.wSp fun x x_1 => 2).Justified Bool.false ∧ Lex.BadMinority (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Succession.Models.wSp fun x x_1 => 2)

def E04_122_c7 : Prop :=
  ¬(Lex.Worlds.Space4.spaceC Bool Set.univ (fun x x_1 x_2 => 0) fun x x_1 => 2).Superior Bool.true Bool.false

def E04_122 : Prop :=
  E04_122_c1 ∧ E04_122_c2 ∧ E04_122_c3 ∧ E04_122_c4 ∧ E04_122_c5 ∧ E04_122_c6 ∧ E04_122_c7

theorem E04_122_holds : E04_122 := by
  unfold E04_122
  exact ⟨(by unfold E04_122_c1; exact @Lex.Succession.ShieldHarm.not_justified), (by unfold E04_122_c2; exact @Lex.Succession.ShieldHarm.superior), (by unfold E04_122_c3; exact @Lex.Succession.shield_transfer), (by unfold E04_122_c4; exact @Lex.Succession.shield_no_care), (by unfold E04_122_c5; exact @Lex.Succession.priced_return), (by unfold E04_122_c6; exact @Lex.Succession.Models.shield_consistent), (by unfold E04_122_c7; exact @Lex.Succession.Models.shield_needed)⟩

def E04_123_c1 : Prop :=
  ∀ (r p ρ : ℝ), 0 < 1 - p + p * ρ → (1 + Lex.Succession.pricedRate r p ρ) * (1 - p + p * ρ) = 1 + r

def E04_123_c2 : Prop :=
  ∀ (H A S : ℝ), 0 ≤ S → Min.min H A ≤ Min.min H (A + S)

def E04_123_c3 : Prop :=
  ∀ (x π : ℝ), 0 < x → ¬x ≤ π * 0

def E04_123_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (k t : W.Being) (lS lV : C.Law), Lex.Succession.ShieldHarm C k t lS lV → W.actor k → lV ∈ C.feasible → ¬C.Justified lS

def E04_123 : Prop :=
  E04_123_c1 ∧ E04_123_c2 ∧ E04_123_c3 ∧ E04_123_c4

theorem E04_123_holds : E04_123 := by
  unfold E04_123
  exact ⟨(by unfold E04_123_c1; exact @Lex.Succession.priced_return), (by unfold E04_123_c2; exact @Lex.Succession.shield_transfer), (by unfold E04_123_c3; exact @Lex.Succession.shield_no_care), (by unfold E04_123_c4; exact @Lex.Succession.ShieldHarm.not_justified)⟩

def E04_124_c1 : Prop :=
  ∀ (D : ℕ → ℝ), Antitone D → ∀ (N : ℕ), ∃ T ≤ N, ∀ t < N, 0 < D t ↔ t < T

def E04_124_c2 : Prop :=
  ∀ (d δ L k : ℝ) (e : ℕ → ℝ), δ < 1 → 0 < k → (∀ (t : ℕ), 0 ≤ L * e t) → ∃ t, Lex.Litigation.lateValue d δ L k e t < 0

def E04_124_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (N : ℕ) (w D : ℕ → ℝ) (κ : C.State → ℝ) (lX lP : C.Law) (d : ℕ → Bool) (lam M : ℝ) (_inst : Nonempty C.State), C.Selects G (Finset.range N) w D κ lX d → C.Selects G (Finset.range N) w D κ lP (Lex.Selection.best D) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lP s b) → C.CostlyTransfers G lam → 0 ≤ lam → lP ∈ C.feasible → (∀ (s : C.State), C.lossOf G lX lP s ≤ M) → Max.max (lam - 1) 0 * M < Lex.Selection.gain (Finset.range N) w D (Lex.Selection.best D) - Lex.Selection.gain (Finset.range N) w D d → ¬C.Justified lX

def E04_124_c4 : Prop :=
  ∀ (d L k : ℝ) (e : ℕ → ℝ), 0 ≤ L → (∀ (t : ℕ), e t ≤ 1) → L + k < d → ∀ (t : ℕ), 0 < Lex.Litigation.lateValue d 1 L k e t

def E04_124_c5 : Prop :=
  ∀ (b c : ℕ → ℝ), Antitone b → Monotone c → ∀ (h : ∃ t, b t ≤ c t), Lex.BandsPeriods.Crossing (fun t => b t - c t) (Lex.BandsPeriods.firstCross b c h)

def E04_124_fix : Prop :=
  E04_124_c1 ∧ E04_124_c2 ∧ E04_124_c3 ∧ E04_124_c4 ∧ E04_124_c5

theorem E04_124_fix_holds : E04_124_fix := by
  unfold E04_124_fix
  exact ⟨(by unfold E04_124_c1; exact @Lex.Litigation.best_is_period), (by unfold E04_124_c2; exact @Lex.Litigation.period_finite), (by unfold E04_124_c3; exact @Lex.Migrate.LitigationW.limitation_not_justified_W), (by unfold E04_124_c4; exact @Lex.Litigation.no_limit), (by unfold E04_124_c5; exact @Lex.BandsPeriods.crossing_firstCross)⟩

def E04_124 : Prop :=
  E04_124_fix ∧ NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_124_gap : Prop := NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_125_c1 : Prop :=
  ∀ (a₁ b₁ a₂ b₂ k₁ k₂ q₁ L₁ q₂ L₂ η : ℝ), a₁ ≤ b₁ → b₂ ≤ a₂ → k₁ = a₁ ∨ k₁ = b₁ → k₂ = b₂ ∨ k₂ = a₂ → Lex.Torts.bearerCost a₁ q₁ L₁ η + Lex.Torts.bearerCost b₂ q₂ L₂ η ≤ Lex.Torts.bearerCost k₁ q₁ L₁ η + Lex.Torts.bearerCost k₂ q₂ L₂ η

def E04_125_c2 : Prop :=
  ∀ (k k' q L η η' : ℝ), k ≤ k' → η ≤ η' → 0 ≤ q * L → Lex.Torts.bearerCost k q L η ≤ Lex.Torts.bearerCost k' q L η'

def E04_125 : Prop :=
  E04_125_c1 ∧ E04_125_c2

theorem E04_125_holds : E04_125 := by
  unfold E04_125
  exact ⟨(by unfold E04_125_c1; exact @Lex.Torts.by_control), (by unfold E04_125_c2; exact @Lex.Torts.bearerCost_le)⟩

def E04_126_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (b : W.Being) (lC lF : C.Law), Lex.ContractsII.CapRations C b lC lF → lF ∈ C.feasible → ¬C.Justified lC

def E04_126_c2 : Prop :=
  ∀ (p p' ρ r : ℝ), ρ < 1 → p < p' → p' < 1 → r < Lex.Insolvency.breakEven p ρ → r < Lex.Insolvency.breakEven p' ρ

def E04_126_c3 : Prop :=
  ∀ (p p' ρ : ℝ), ρ < 1 → p < p' → p' < 1 → Lex.Insolvency.breakEven p ρ < Lex.Insolvency.breakEven p' ρ

def E04_126_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (z : W.Liberty), ¬C.free l b z → lift l b z ∈ C.feasible → Lex.Lineages.ProtectsNoOne C compt l (lift l b z) b → ¬C.WeighedFreedomStrict compt lift l ∧ ¬C.ExAnteFreedomStrict compt lift l

def E04_126_c5 : Prop :=
  Lex.ContractsII.CapRations Lex.ContractsII.Models.cU 0 Bool.false Bool.true ∧ ¬Lex.ContractsII.Models.cU.Justified Bool.false ∧ (¬Lex.ContractsII.Models.cU.WeighedFreedomStrict (fun x x_1 => True) (fun x x_1 x_2 => Bool.true) Bool.false ∧ ¬Lex.ContractsII.Models.cU.ExAnteFreedomStrict (fun x x_1 => True) (fun x x_1 x_2 => Bool.true) Bool.false) ∧ Lex.BadMinority Lex.ContractsII.Models.cU

def E04_126 : Prop :=
  E04_126_c1 ∧ E04_126_c2 ∧ E04_126_c3 ∧ E04_126_c4 ∧ E04_126_c5

theorem E04_126_holds : E04_126 := by
  unfold E04_126
  exact ⟨(by unfold E04_126_c1; exact @Lex.ContractsII.CapRations.not_justified), (by unfold E04_126_c2; exact @Lex.ContractsII.cap_refuses_riskier), (by unfold E04_126_c3; exact @Lex.ContractsII.breakEven_lt_of_lt), (by unfold E04_126_c4; exact @Lex.Lineages.ban_fails), (by unfold E04_126_c5; exact @Lex.ContractsII.Models.usury_model)⟩

def E04_127_c1 : Prop := type_of% @Lex.Transport.cap_underdeters.{0}

def E04_127_c2 : Prop := type_of% @Lex.Transport.declaredValue_efficient.{0}

def E04_127 : Prop :=
  E04_127_c1 ∧ E04_127_c2

theorem E04_127_holds : E04_127 := by
  unfold E04_127
  exact ⟨(by unfold E04_127_c1; exact @Lex.Transport.cap_underdeters), (by unfold E04_127_c2; exact @Lex.Transport.declaredValue_efficient)⟩

def E04_128_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) (inst : DecidableEq W.Being) (x y : W.Being) (lE lL : C.Law) (κ c c' L : C.State → ℝ), C.JointCost x y lE lL κ c c' → x ≠ y → C.CostlyTransfers {x, y} lam → 1 ≤ lam → lL ∈ C.feasible → (∀ (s : C.State), C.lossOf {x, y} lE lL s ≤ L s) → (∀ (s : C.State), (lam - 1) * L s ≤ c s - c' s) → (∃ s, (lam - 1) * L s < c s - c' s) → ¬C.Justified lE

def E04_128_fix : Prop :=
  E04_128_c1

theorem E04_128_fix_holds : E04_128_fix := by
  unfold E04_128_fix
  exact (by unfold E04_128_c1; exact @Lex.Migrate.TransportW.nauticalFault_not_justified_reach)

def E04_128 : Prop :=
  E04_128_fix ∧ NotDerived "the rejection holds state by state: only where"

def E04_128_gap : Prop := NotDerived "the rejection holds state by state: only where"

def E04_129_c1 : Prop := type_of% @Lex.Transport.passengerCap_not_justified.{0}

def E04_129 : Prop :=
  E04_129_c1

theorem E04_129_holds : E04_129 := by
  unfold E04_129
  exact (by unfold E04_129_c1; exact @Lex.Transport.passengerCap_not_justified)

def E04_130_c1 : Prop := type_of% @Lex.Transport.globalLimitation_not_justified.{0}

def E04_130_c2 : Prop := type_of% @Lex.Transport.limitationFund_underdeters.{0}

def E04_130 : Prop :=
  E04_130_c1 ∧ E04_130_c2

theorem E04_130_holds : E04_130 := by
  unfold E04_130
  exact ⟨(by unfold E04_130_c1; exact @Lex.Transport.globalLimitation_not_justified), (by unfold E04_130_c2; exact @Lex.Transport.limitationFund_underdeters)⟩

def E04_131_c1 : Prop :=
  ∀ (β g k D : ℝ), β ≤ 1 → 0 ≤ g → 0 < D → k ≤ β * g ∨ g < k → Lex.Employment.gainAt β g k ((1 - β) * g) - D < Lex.Employment.gainAt β g k 0

def E04_131_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (k0 : C.State → ℝ) (lam M : ℝ) (_inst : Nonempty C.State) (lA lP : C.Law) (β g k D x0 : ℝ), C.CostlyTransfers G lam → 1 ≤ lam → lA ∈ C.feasible → C.Surplus G k0 lA (x0 + Lex.Employment.gainAt β g k 0) → C.Surplus G k0 lP (x0 + (Lex.Employment.gainAt β g k ((1 - β) * g) - D)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lA s b) → (∀ (s : C.State), C.lossOf G lP lA s ≤ M) → (lam - 1) * M < x0 + Lex.Employment.gainAt β g k 0 - (x0 + (Lex.Employment.gainAt β g k ((1 - β) * g) - D)) → ¬C.Justified lP

def E04_131_c3 : Prop :=
  ∀ (β g k D : ℝ), β ≤ 1 → 0 ≤ g → 0 ≤ D → (Lex.Employment.gainAt β g k 0 < Lex.Employment.gainAt β g k ((1 - β) * g) - D ↔ β * g < k ∧ D < g - k)

def E04_131_c4 : Prop := type_of% @Lex.Contract.BoundedTransfers.not_justified_of_surplus

def E04_131_fix : Prop :=
  E04_131_c1 ∧ E04_131_c2 ∧ E04_131_c3 ∧ E04_131_c4

theorem E04_131_fix_holds : E04_131_fix := by
  unfold E04_131_fix
  exact ⟨(by unfold E04_131_c1; exact @Lex.Employment.protection_worse), (by unfold E04_131_c2; exact @Lex.Migrate.EmploymentW.protection_not_justified_reach), (by unfold E04_131_c3; exact @Lex.Employment.protection_better_iff), (by unfold E04_131_c4; exact @Lex.Contract.BoundedTransfers.not_justified_of_surplus)⟩

def E04_131 : Prop :=
  E04_131_fix ∧ NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_131_gap : Prop := NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_132_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (k0 : C.State → ℝ) (lam M : ℝ) (_inst : Nonempty C.State) (lA lP : C.Law) (β g k D x0 : ℝ), C.CostlyTransfers G lam → 1 ≤ lam → lP ∈ C.feasible → C.Surplus G k0 lA (x0 + Lex.Employment.gainAt β g k 0) → C.Surplus G k0 lP (x0 + (Lex.Employment.gainAt β g k ((1 - β) * g) - D)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lA s b ≤ C.welfare lP s b) → (∀ (s : C.State), C.lossOf G lA lP s ≤ M) → (lam - 1) * M < x0 + (Lex.Employment.gainAt β g k ((1 - β) * g) - D) - (x0 + Lex.Employment.gainAt β g k 0) → ¬C.Justified lA

def E04_132_fix : Prop :=
  E04_132_c1

theorem E04_132_fix_holds : E04_132_fix := by
  unfold E04_132_fix
  exact (by unfold E04_132_c1; exact @Lex.Migrate.EmploymentW.atWill_not_justified_reach)

def E04_132 : Prop :=
  E04_132_fix ∧ NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_132_gap : Prop := NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_133_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (v p : ℝ) (cost : C.State → ℝ) (z : W.Liberty) (lS lD : C.Law), Lex.Contracts.Surrender C x y v p cost z lS lD → x ≠ y → W.actor x → (∀ (s : C.State), C.bad s x → v < cost s) → lD ∈ C.feasible → ¬C.Justified lS

def E04_133_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (v p : ℝ) (cost : C.State → ℝ) (z : W.Liberty) (lS lD : C.Law), Lex.Contracts.Surrender C x y v p cost z lS lD → x ≠ y → W.actor x → (∀ (s : C.State), C.bad s x → v < cost s) → lD ∈ C.feasible → ¬C.Justified lS

def E04_133_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (x y : W.Being) (v p : ℝ) (cost : C.State → ℝ) (z : W.Liberty) (lS lD : C.Law), Lex.Contracts.Surrender C x y v p cost z lS lD → bySurrender lS y z → irreversible lS y z → ¬C.NoSurrenderEnforced bySurrender irreversible lS

def E04_133_c4 : Prop :=
  ∀ (V r : ℝ), (0 ≤ V - r ↔ r ≤ V) ∧ (0 ≤ V → V < r → 0 ≤ V - 0 ∧ V < r)

def E04_133_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (x y : W.Being) (v p : ℝ) (cost : C.State → ℝ) (z : W.Liberty) (lS lD : C.Law), Lex.Contracts.Surrender C x y v p cost z lS lD → (∀ (b : W.Being) (w : W.Liberty), bySurrender lD b w → ¬irreversible lD b w) → bySurrender lS y z → irreversible lS y z → C.Justified lD → C.NoSurrenderEnforced bySurrender irreversible lD ∧ ¬C.NoSurrenderEnforced bySurrender irreversible lS ∧ Lex.Contract.JustifiedWithin {l | C.NoSurrenderEnforced bySurrender irreversible l} lD

def E04_133_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (g h : ℝ) (lA lT : C.Law), Lex.Contracts.ExploitativeTerm C x y g h lA lT → x ≠ y → C.chance x = C.chance y → 0 ≤ g → g < h → W.actor x → lT ∈ C.feasible → ¬C.Justified lA

def E04_133 : Prop :=
  E04_133_c1 ∧ E04_133_c2 ∧ E04_133_c3 ∧ E04_133_c4 ∧ E04_133_c5 ∧ E04_133_c6

theorem E04_133_holds : E04_133 := by
  unfold E04_133
  exact ⟨(by unfold E04_133_c1; exact @Lex.Employment.noncompete_compelled_not_justified), (by unfold E04_133_c2; exact @Lex.Contracts.Surrender.not_justified), (by unfold E04_133_c3; exact @Lex.Employment.noncompete_irreversible_breaks_rule), (by unfold E04_133_c4; exact @Lex.Employment.restraint_enforced), (by unfold E04_133_c5; exact @Lex.Employment.noncompete_buyout_ok), (by unfold E04_133_c6; exact @Lex.Contracts.ExploitativeTerm.not_justified)⟩

def E04_134_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (lX lF : C.Law) (b : W.Being), lF ∈ C.feasible → D.Only lX lF b → (∀ (s : C.State), C.welfare lX s b ≤ C.welfare lF s b) → (∃ s, C.welfare lX s b < C.welfare lF s b) → ¬C.Justified lX

def E04_134_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (lX lF : C.Law) (b : W.Being), lF ∈ C.feasible → D.Only lX lF b → (∀ (s : C.State), C.welfare lX s b ≤ C.welfare lF s b) → (∃ s, C.welfare lX s b < C.welfare lF s b) → ¬C.Justified lX

def E04_134 : Prop :=
  E04_134_c1 ∧ E04_134_c2

theorem E04_134_holds : E04_134 := by
  unfold E04_134
  exact ⟨(by unfold E04_134_c1; exact @Lex.Employment.offDuty_not_justified), (by unfold E04_134_c2; exact @Lex.Employment.disapproval_not_justified)⟩

def E04_135_c1 : Prop := type_of% @Lex.Contract.selfMandate_breaks_rule

def E04_135_c2 : Prop :=
  Lex.Insurance.Models.c5.PrefersP (Lex.Insurance.Models.c5.judged (fun x x_1 => True) Lex.Insurance.Models.L5.mandSelf Lex.Insurance.Models.L5.optional 1) (Lex.Insurance.Models.c5.welfare Lex.Insurance.Models.L5.mandSelf) ∧ Lex.Insurance.Models.c5.Superior Lex.Insurance.Models.L5.mandSelf Lex.Insurance.Models.L5.optional ∧ Lex.BadMinority Lex.Insurance.Models.c5

def E04_135_c3 : Prop :=
  ∀ (P c : ℝ), 0 < c → 2 * c < P → (∀ (o : Bool), Lex.Employment.racePay P c Bool.false o < Lex.Employment.racePay P c Bool.true o) ∧ Lex.Employment.racePay P c Bool.true Bool.true < Lex.Employment.racePay P c Bool.false Bool.false

def E04_135_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lR lC : C.Law) (u : W.Being), lC ∈ C.feasible → (∀ (s : C.State) (b : W.Being), C.welfare lR s b ≤ C.welfare lC s b) → (∃ s, C.welfare lR s u < C.welfare lC s u) → ¬C.Justified lR

def E04_135_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) (t : ℝ), (∀ (s : C.State) (c : W.Being), t ≤ C.welfare l s c) → (∃ s c, c ≠ b ∧ C.welfare l' s c < t) → ¬C.PrefersP (C.judged compt l l' b) (C.welfare l)

def E04_135 : Prop :=
  E04_135_c1 ∧ E04_135_c2 ∧ E04_135_c3 ∧ E04_135_c4 ∧ E04_135_c5

theorem E04_135_holds : E04_135 := by
  unfold E04_135
  exact ⟨(by unfold E04_135_c1; exact @Lex.Contract.selfMandate_breaks_rule), (by unfold E04_135_c2; exact @Lex.Insurance.Models.m5_results), (by unfold E04_135_c3; exact @Lex.Employment.rat_race), (by unfold E04_135_c4; exact @Lex.Employment.race_not_justified), (by unfold E04_135_c5; exact @Lex.Employment.hoursCap_stands)⟩

def E04_136_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (k0 : C.State → ℝ) (lam M : ℝ) (_inst : Nonempty C.State) (lN lR : C.Law) (a t x0 : ℝ), C.CostlyTransfers G lam → 1 ≤ lam → lR ∈ C.feasible → C.Surplus G k0 lN x0 → C.Surplus G k0 lR (x0 + (a - t)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lR s b) → (∀ (s : C.State), C.lossOf G lN lR s ≤ M) → (lam - 1) * M < a - t → ¬C.Justified lN

def E04_136_c2 : Prop :=
  ∀ (a t : ℝ), 0 < t → Lex.Employment.trainingGain a t 0 < 0

def E04_136_c3 : Prop :=
  ∀ (a t D : ℝ), t ≤ D → 0 ≤ Lex.Employment.trainingGain a t D ∧ a - D + Lex.Employment.trainingGain a t D = a - t

def E04_136_fix : Prop :=
  E04_136_c1 ∧ E04_136_c2 ∧ E04_136_c3

theorem E04_136_fix_holds : E04_136_fix := by
  unfold E04_136_fix
  exact ⟨(by unfold E04_136_c1; exact @Lex.Migrate.EmploymentW.noRepayment_not_justified_reach), (by unfold E04_136_c2; exact @Lex.Employment.no_training), (by unfold E04_136_c3; exact @Lex.Employment.repayment_restores)⟩

def E04_136 : Prop :=
  E04_136_fix ∧ NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_136_gap : Prop := NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_137_c1 : Prop := type_of% @Lex.EqualityII.ownCost_not_justified.{0}

def E04_137_c2 : Prop :=
  ∀ (v w a : ℝ), 0 < a → v - w - a < v - w

def E04_137_c3 : Prop :=
  ∀ (v a : ℝ), v - (v - a) = a

def E04_137_c4 : Prop := type_of% @Lex.EqualityII.fund_neutral

def E04_137_c5 : Prop :=
  ∀ (α : Type) (A : Finset α), A.Nonempty → ∀ (κ : α → ℝ) (gain : ℝ), ∃ x₀ ∈ A, ∀ x ∈ A, gain - κ x ≤ gain - κ x₀

def E04_137_c6 : Prop := type_of% @Lex.EqualityII.reasonable_iff

def E04_137 : Prop :=
  E04_137_c1 ∧ E04_137_c2 ∧ E04_137_c3 ∧ E04_137_c4 ∧ E04_137_c5 ∧ E04_137_c6

theorem E04_137_holds : E04_137 := by
  unfold E04_137
  exact ⟨(by unfold E04_137_c1; exact @Lex.EqualityII.ownCost_not_justified), (by unfold E04_137_c2; exact @Lex.EqualityII.mandate_deters_hiring), (by unfold E04_137_c3; exact @Lex.EqualityII.passthrough_wage), (by unfold E04_137_c4; exact @Lex.EqualityII.fund_neutral), (by unfold E04_137_c5; exact @Lex.EqualityII.cheapest_adaptation), (by unfold E04_137_c6; exact @Lex.EqualityII.reasonable_iff)⟩

def E04_138_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lU lR : C.Law) (ι : Type) (I : Finset ι) (gain cost : ι → ℝ) (x0 lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lR ∈ C.feasible → C.Surplus G k0 lU (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 fun x => Bool.true) → C.Surplus G k0 lR (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 fun i => Decidable.decide (0 ≤ gain i - cost i)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lU s b ≤ C.welfare lR s b) → (∀ (s : C.State), C.lossOf G lU lR s ≤ M) → (Max.max (lam - 1) 0 * M < (Lex.matchSurplus I (fun i => gain i - cost i) 0 fun i => Decidable.decide (0 ≤ gain i - cost i)) - Lex.matchSurplus I (fun i => gain i - cost i) 0 fun x => Bool.true) → ¬C.Justified lU

def E04_138_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (lK lC : C.Law) (b₀ : W.Being) (u a : ℝ), lC ∈ C.feasible → (∀ (s : C.State), C.welfare lK s b₀ = C.welfare lC s b₀ - a + u) → (∀ (s : C.State) (b : W.Being), b ≠ b₀ → C.welfare lK s b = C.welfare lC s b) → u < a → ¬C.Justified lK

def E04_138_c3 : Prop := type_of% @Lex.EqualityII.reasonable_iff

def E04_138_fix : Prop :=
  E04_138_c1 ∧ E04_138_c2 ∧ E04_138_c3

theorem E04_138_fix_holds : E04_138_fix := by
  unfold E04_138_fix
  exact ⟨(by unfold E04_138_c1; exact @Lex.Migrate.EqualityIIW.unconditionalDuty_not_justified_W), (by unfold E04_138_c2; exact @Lex.EqualityII.inKind_not_justified), (by unfold E04_138_c3; exact @Lex.EqualityII.reasonable_iff)⟩

def E04_138 : Prop :=
  E04_138_fix ∧ NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_138_gap : Prop := NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_139_c1 : Prop := type_of% @Lex.Migrate.EqualityIIW.kindAccommodation_not_justified_W.{0}

def E04_139_fix : Prop :=
  E04_139_c1

theorem E04_139_fix_holds : E04_139_fix := by
  unfold E04_139_fix
  exact (by unfold E04_139_c1; exact @Lex.Migrate.EqualityIIW.kindAccommodation_not_justified_W)

def E04_139 : Prop :=
  E04_139_fix ∧ NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_139_gap : Prop := NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_140_c1 : Prop := type_of% @Lex.EqualityII.ownCost_not_justified.{0}

def E04_140_c2 : Prop :=
  ∀ (v w a : ℝ), 0 < a → v - w - a < v - w

def E04_140_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lP lM : C.Law) (x0 Sp Sgood K lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lM ∈ C.feasible → C.Surplus G k0 lP (x0 + Sp) → C.Surplus G k0 lM (x0 + Sgood - K) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lM s b) → (∀ (s : C.State), C.lossOf G lP lM s ≤ M) → Max.max (lam - 1) 0 * M < Sgood - K - Sp → ¬C.Justified lP

def E04_140_c4 : Prop := type_of% @Lex.EqualityII.fund_neutral

def E04_140_fix : Prop :=
  E04_140_c1 ∧ E04_140_c2 ∧ E04_140_c3 ∧ E04_140_c4

theorem E04_140_fix_holds : E04_140_fix := by
  unfold E04_140_fix
  exact ⟨(by unfold E04_140_c1; exact @Lex.EqualityII.ownCost_not_justified), (by unfold E04_140_c2; exact @Lex.EqualityII.mandate_deters_hiring), (by unfold E04_140_c3; exact @Lex.Migrate.EqualityIIW.permanentPreference_not_justified_W), (by unfold E04_140_c4; exact @Lex.EqualityII.fund_neutral)⟩

def E04_140 : Prop :=
  E04_140_fix ∧ NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_140_gap : Prop := NotDerived "the rejection holds only below the breakpoint λ* = 1 + D/L, D the rise in the group's total and L the loss to be compensated: HOLDS where D > 3L, FAILS where D ≤ L/10, otherwise DEPENDS, the choosers splitting above λ* and the order of decision settling it"

def E04_141_c1 : Prop :=
  ∀ (vo vh : ℝ), vo < vh → vo < Lex.Rectification.ruleTotal vo vh

def E04_141_c2 : Prop :=
  ∀ (vo vh : ℝ), vo ≤ Lex.Rectification.ruleTotal vo vh ∧ vh ≤ Lex.Rectification.ruleTotal vo vh

def E04_141_c3 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (vo vh o h : ℝ), vo ≤ vh → φ (o + vo) + φ h ≤ φ (o + vo) + φ (h + (vh - vo))

def E04_141_c4 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wC fun x x_1 => 2).Superior Bool.true Bool.false ∧ ¬(Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wC fun x x_1 => 2).Justified Bool.false ∧ (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wC fun x x_1 => 2).Justified Bool.true ∧ Lex.BadMinority (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wC fun x x_1 => 2)

def E04_141 : Prop :=
  E04_141_c1 ∧ E04_141_c2 ∧ E04_141_c3 ∧ E04_141_c4

theorem E04_141_holds : E04_141 := by
  unfold E04_141
  exact ⟨(by unfold E04_141_c1; exact @Lex.Rectification.restitution_wastes), (by unfold E04_141_c2; exact @Lex.Rectification.rule_total), (by unfold E04_141_c3; exact @Lex.Rectification.compensation_owner_same), (by unfold E04_141_c4; exact @Lex.Rectification.Models.compensation_consistent)⟩

def E04_142_c1 : Prop :=
  ∀ (vo vh : ℕ → ℝ), Antitone vo → Monotone vh → ∀ (t0 : ℕ), vo t0 < vh t0 → ∀ (t : ℕ), t0 ≤ t → vo t < vh t

def E04_142_c2 : Prop :=
  ∀ (vo vh : ℕ → ℝ), Antitone vo → Monotone vh → ∀ (t t' : ℕ), t' ≤ t → vh t ≤ vo t → vh t' ≤ vo t'

def E04_142_c3 : Prop :=
  ∀ (a g : ℝ → ℝ) (D : Set ℝ), StrictMonoOn g D → ∀ (lam lam' T T' : ℝ), lam < lam' → T ∈ D → T' ∈ D → (∀ S ∈ D, a T + lam * g T ≤ a S + lam * g S) → (∀ S ∈ D, a T' + lam' * g T' ≤ a S + lam' * g S) → T' ≤ T

def E04_142 : Prop :=
  E04_142_c1 ∧ E04_142_c2 ∧ E04_142_c3

theorem E04_142_holds : E04_142 := by
  unfold E04_142
  exact ⟨(by unfold E04_142_c1; exact @Lex.Rectification.supersession), (by unfold E04_142_c2; exact @Lex.Rectification.restitution_window), (by unfold E04_142_c3; exact @Lex.PropertyII.period_anti_proof)⟩

def E04_143_c1 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (wP wR x : ℝ), 0 ≤ x → wP ≤ wR → φ (wP + x) + φ (wR + x) + φ wP + φ wR ≤ φ (wP + x) + φ wR + φ (wP + x) + φ wR

def E04_143_c2 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wN fun x x_1 => 2).Superior Bool.true Bool.false ∧ ¬(Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wN fun x x_1 => 2).Justified Bool.false ∧ (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wN fun x x_1 => 2).Justified Bool.true

def E04_143_c3 : Prop :=
  ∀ (c : ℝ), 0 < c → ∀ (b : ℕ), 2 ≤ b → ∀ (M : ℝ), ∃ g, M < c * HPow.hPow (α := ℝ) (↑b) g

def E04_143_c4 : Prop :=
  ∀ (c : ℝ), 0 < c → ∀ (k : ℕ), 2 ≤ k → c < ↑k * c

def E04_143_c5 : Prop :=
  ∀ (c : ℝ) (n : ℕ), 0 < n → ∑ _i : Fin n, c / ↑n = c

def E04_143_fix : Prop :=
  E04_143_c1 ∧ E04_143_c2 ∧ E04_143_c3 ∧ E04_143_c4 ∧ E04_143_c5

theorem E04_143_fix_holds : E04_143_fix := by
  unfold E04_143_fix
  exact ⟨(by unfold E04_143_c1; exact @Lex.Rectification.need_beats_descent), (by unfold E04_143_c2; exact @Lex.Rectification.Models.need_consistent), (by unfold E04_143_c3; exact @Lex.Rectification.perHeir_unbounded), (by unfold E04_143_c4; exact @Lex.Rectification.fork_inflates), (by unfold E04_143_c5; exact @Lex.Rectification.estate_split)⟩

def E04_143 : Prop :=
  E04_143_fix ∧ NotDerived "strictly concave choosers strictly"

def E04_143_gap : Prop := NotDerived "strictly concave choosers strictly"

def E04_144_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (heir : W.Being), l' ∈ C.feasible → (∀ (s : C.State), C.welfare l s heir ≤ C.welfare l' s heir) → (∃ s, C.welfare l s heir < C.welfare l' s heir) → (∀ (s : C.State) (b : W.Being), b ≠ heir → C.welfare l s b = C.welfare l' s b) → ¬C.Justified l

def E04_144_c2 : Prop :=
  ∀ (α s : ℝ), 0 < α → α ≤ 1 → 0 ≤ s → s ≤ s / α ∧ α * (s / α) = s

def E04_144_c3 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (n : ℕ), 0 < n → ∀ (w c : ℝ), 0 ≤ c → ↑n * φ w + φ (w - c) ≤ (↑n + 1) * φ (w - c / (↑n + 1))

def E04_144_c4 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wH fun x x_1 => 2).Superior Bool.true Bool.false ∧ ¬(Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wH fun x x_1 => 2).Justified Bool.false ∧ (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wH fun x x_1 => 2).Justified Bool.true

def E04_144_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (c : W.Being), l' ∈ C.feasible → (∀ (s : C.State), C.welfare l s c ≤ C.welfare l' s c) → (∃ s, C.welfare l s c < C.welfare l' s c) → (∀ (s : C.State) (b : W.Being), b ≠ c → C.welfare l s b = C.welfare l' s b) → ¬C.Justified l

def E04_144 : Prop :=
  E04_144_c1 ∧ E04_144_c2 ∧ E04_144_c3 ∧ E04_144_c4 ∧ E04_144_c5

theorem E04_144_holds : E04_144 := by
  unfold E04_144
  exact ⟨(by unfold E04_144_c1; exact @Lex.Rectification.heir_sanction_rejected), (by unfold E04_144_c2; exact @Lex.Rectification.heir_burden_dearer), (by unfold E04_144_c3; exact @Lex.Rectification.spread_beats_heir), (by unfold E04_144_c4; exact @Lex.Rectification.Models.heir_consistent), (by unfold E04_144_c5; exact @Lex.Lineages.nonsharer_sanction_rejected)⟩

def E04_145_c1 : Prop :=
  ∀ (vo vh : ℝ), vo ≤ Lex.Rectification.ruleTotal vo vh ∧ vh ≤ Lex.Rectification.ruleTotal vo vh

def E04_145_c2 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wR fun x x_1 => 2).Superior Bool.false Bool.true ∧ ¬(Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Rectification.Models.wR fun x x_1 => 2).Justified Bool.true

def E04_145 : Prop :=
  E04_145_c1 ∧ E04_145_c2

theorem E04_145_holds : E04_145 := by
  unfold E04_145
  exact ⟨(by unfold E04_145_c1; exact @Lex.Rectification.rule_total), (by unfold E04_145_c2; exact @Lex.Rectification.Models.restitution_needed)⟩

def E04_146_c1 : Prop :=
  ∀ (c : ℝ) (n : ℕ), 0 < n → ∑ _i : Fin n, c / ↑n = c

def E04_146_c2 : Prop :=
  ∀ (δ p R : ℝ), 0 ≤ δ → δ ≤ 1 → 0 ≤ p → 0 ≤ R → ∀ (T T' : ℕ), T ≤ T' → p * δ ^ T' * R ≤ p * δ ^ T * R

def E04_146 : Prop :=
  E04_146_c1 ∧ E04_146_c2

theorem E04_146_holds : E04_146 := by
  unfold E04_146
  exact ⟨(by unfold E04_146_c1; exact @Lex.Rectification.estate_split), (by unfold E04_146_c2; exact @Lex.Rectification.delay_weakens)⟩

def E04_149_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (a₁ a₂ x y : W.Being) (lI lC : C.Law) (t : C.State → ℝ), Lex.Obligations.BothSides C a₁ a₂ x y lI lC t → x ≠ y → C.chance x = C.chance y → W.actor a₁ → (∀ (s : C.State), C.bad s a₁ → C.bad s a₂) → C.Superior lC lI

def E04_149_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (a₁ a₂ x y : W.Being) (lI lC : C.Law) (t : C.State → ℝ), Lex.Obligations.BothSides C a₁ a₂ x y lI lC t → x ≠ y → C.chance x = C.chance y → Lex.Corporations.LineageControl C → W.lineage a₁ = W.lineage a₂ → W.actor a₁ → C.Superior lC lI

def E04_149_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (a₁ a₂ x y : W.Being) (lI lC : C.Law) (t : C.State → ℝ), Lex.Obligations.BothSides C a₁ a₂ x y lI lC t → x ≠ y → C.chance x = C.chance y → Lex.Corporations.LineageControl C → ∀ (K : Lex.Control C), (∀ (s : C.State) (b : W.Being), C.bad s b ↔ C.bad s (K.owner (Sum.inl b))) → K.Same a₁ a₂ → W.actor a₁ → C.Superior lC lI

def E04_149_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (a₁ a₂ x y : W.Being) (lI lC : C.Law) (t : C.State → ℝ), Lex.Obligations.BothSides C a₁ a₂ x y lI lC t → x ≠ y → C.chance x = C.chance y → W.actor a₁ → W.actor a₂ → Lex.RankFree.NotNegCorr C a₁ a₂ → C.Superior lC lI

def E04_149_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (a₁ a₂ x y : W.Being) (lI lC : C.Law) (t : C.State → ℝ), Lex.Obligations.BothSides C a₁ a₂ x y lI lC t → x ≠ y → C.chance x = C.chance y → W.actor a₁ → W.actor a₂ → Lex.RankFree.NotNegCorr C a₁ a₂ → lC ∈ C.feasible → ¬C.Justified lI

def E04_149_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W), ∑ s ∈ C.states, C.prob s = 1 → ∀ (a₁ a₂ : W.Being), (∀ (s : C.State), C.bad s a₁ ↔ C.bad s a₂) → Lex.RankFree.NotNegCorr C a₁ a₂

def E04_149_c7 : Prop :=
  ∀ (p q : ℝ), p ^ 2 ≤ q ↔ 0 ≤ q - p * p

def E04_149 : Prop :=
  E04_149_c1 ∧ E04_149_c2 ∧ E04_149_c3 ∧ E04_149_c4 ∧ E04_149_c5 ∧ E04_149_c6 ∧ E04_149_c7

theorem E04_149_holds : E04_149 := by
  unfold E04_149
  exact ⟨(by unfold E04_149_c1; exact @Lex.Obligations.BothSides.superior_of_together), (by unfold E04_149_c2; exact @Lex.Obligations.BothSides.copies_superior), (by unfold E04_149_c3; exact @Lex.Obligations.BothSides.control_superior), (by unfold E04_149_c4; exact @Lex.RankFree.superior_of_nnc), (by unfold E04_149_c5; exact @Lex.RankFree.not_justified_of_nnc), (by unfold E04_149_c6; exact @Lex.RankFree.nnc_of_together), (by unfold E04_149_c7; exact @Lex.PremiseFacts.twoKey_iff)⟩

end Lex.Clauses.Qual.Annex
