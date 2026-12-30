import Lex.Accountability
import Lex.Adjudication
import Lex.Administration
import Lex.Axioms
import Lex.BasicIncome
import Lex.BoundedTransfers
import Lex.Clauses.Qual.FeaturesAnnex
import Lex.Concentration
import Lex.CostBenefit
import Lex.CounterConst
import Lex.Courts
import Lex.Cyberspace
import Lex.Defence
import Lex.Derived
import Lex.DueProcess
import Lex.EducationII
import Lex.Elections
import Lex.Evidence
import Lex.ExportRenewal
import Lex.FederalCourts
import Lex.Freedom
import Lex.International
import Lex.MarketFailures
import Lex.Markets
import Lex.Migrate.TransitionsW
import Lex.NationalSecurity
import Lex.Organs
import Lex.OrgansII
import Lex.Peace
import Lex.PropertyII
import Lex.PublicDebt
import Lex.Rectification
import Lex.Regulation
import Lex.Representation
import Lex.SocialInsurance
import Lex.Space
import Lex.Speech
import Lex.Subsidiarity
import Lex.Tax
import Lex.TermsEmergencies
import Lex.Transitions
import Lex.Treaties
import Lex.VotingMath
import Lex.WeightedSupermajority

set_option linter.unusedVariables false

universe u_1 u_2 u_3 u_4 u_5 u_6

namespace Lex.Clauses.Qual.Annex

def E02_71_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lC lD : C.Law) (R : Lex.Organs.NoConfidence C lC lD), (∀ (s : C.State), R.remove s → R.named s) → ∀ (s : C.State) (b : W.Being), C.welfare lD s b ≤ C.welfare lC s b

def E02_71_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lC lD : C.Law) (R : Lex.Organs.NoConfidence C lC lD), (∀ (s : C.State), R.remove s → R.named s) → (∃ s b, R.remove s ∧ 0 < R.vacuum b) → C.Superior lC lD

def E02_71_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lC lD : C.Law) (R : Lex.Organs.NoConfidence C lC lD), lC ∈ C.feasible → (∀ (s : C.State), R.remove s → R.named s) → (∃ s b, R.remove s ∧ 0 < R.vacuum b) → ¬C.Justified lD

def E02_71_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lC lD : C.Law) (R : Lex.Organs.NoConfidence C lC lD) (s : C.State), R.remove s → ¬R.named s → ∀ (b : W.Being), C.welfare lD s b - C.welfare lC s b = R.after s b - R.vacuum b - R.kept s b

def E02_71_c5 : Prop :=
  (Lex.Organs.Models.ncC Bool.false).Superior Bool.false Bool.true ∧ ¬(Lex.Organs.Models.ncC Bool.false).Justified Bool.true

def E02_71 : Prop :=
  E02_71_c1 ∧ E02_71_c2 ∧ E02_71_c3 ∧ E02_71_c4 ∧ E02_71_c5

theorem E02_71_holds : E02_71 := by
  unfold E02_71
  exact ⟨(by unfold E02_71_c1; exact @Lex.Organs.NoConfidence.le), (by unfold E02_71_c2; exact @Lex.Organs.NoConfidence.superior), (by unfold E02_71_c3; exact @Lex.Organs.NoConfidence.not_justified), (by unfold E02_71_c4; exact @Lex.Organs.NoConfidence.negative_majority), (by unfold E02_71_c5; exact @Lex.Organs.Models.nc_negative)⟩

def E02_72_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lB lD : C.Law) (R : Lex.Organs.Delegation C lS lB lD) (s : C.State) (b : W.Being), C.welfare lD s b ≤ C.welfare lB s b

def E02_72_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lB lD : C.Law) (R : Lex.Organs.Delegation C lS lB lD), 0 < R.extra → (∃ s b, C.bad s R.agent ∧ 0 < R.k b) → C.Superior lB lD

def E02_72_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lB lD : C.Law) (R : Lex.Organs.Delegation C lS lB lD), lB ∈ C.feasible → 0 < R.extra → (∃ s b, C.bad s R.agent ∧ 0 < R.k b) → ¬C.Justified lD

def E02_72_c4 : Prop :=
  ¬Lex.Organs.Models.delC.Justified 2

def E02_72 : Prop :=
  E02_72_c1 ∧ E02_72_c2 ∧ E02_72_c3 ∧ E02_72_c4

theorem E02_72_holds : E02_72 := by
  unfold E02_72
  exact ⟨(by unfold E02_72_c1; exact @Lex.Organs.Delegation.bounded_le), (by unfold E02_72_c2; exact @Lex.Organs.Delegation.bounded_superior), (by unfold E02_72_c3; exact @Lex.Organs.Delegation.open_not_justified), (by unfold E02_72_c4; exact @Lex.Organs.Models.deleg_open_not_justified)⟩

def E02_73_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lD : C.Law) (R : Lex.Courts.Reform C lS lD) (det : C.State → Prop), (∀ (s : C.State) (b : W.Being), R.wrong' s b ↔ R.wrong s b ∧ ¬det s) → R.Progressive → R.burden < ∑ b ∈ R.parties, C.chance b * R.L b * Lex.Courts.mass C (fun s b => R.wrong s b ∧ det s) b → C.Superior lD lS

def E02_73_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lD : C.Law) (R : Lex.Courts.Reform C lS lD), R.gain < R.burden → ¬C.Superior lD lS

def E02_73_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lD : C.Law) (R : Lex.Courts.Reform C lS lD), C.feasible = {lS, lD} → R.gain < R.burden → C.Justified lS

def E02_73_c4 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal), Lex.BadMinority (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.Two3.M (Lex.Administration.Models.wDS (1 / 4))) ∧ Lex.Contract.Justified (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.Two3.M (Lex.Administration.Models.wDS (1 / 4))) Bool.true ∧ ¬Lex.Contract.Justified (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.Two3.M (Lex.Administration.Models.wDS (1 / 4))) Bool.false

def E02_73 : Prop :=
  E02_73_c1 ∧ E02_73_c2 ∧ E02_73_c3 ∧ E02_73_c4

theorem E02_73_holds : E02_73 := by
  unfold E02_73
  exact ⟨(by unfold E02_73_c1; exact @Lex.Administration.disclosure_superior), (by unfold E02_73_c2; exact @Lex.Administration.privacy_exception), (by unfold E02_73_c3; exact @Lex.Administration.secrecy_justified), (by unfold E02_73_c4; exact @Lex.Administration.Models.ds_model)⟩

def E02_74_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e r p c β : ℝ), 0 ≤ e → 0 ≤ p → p ≤ 1 → 0 ≤ c → 0 ≤ β → (1 - p) * c ≤ r → r ≤ 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.OrgansII.rate1 e p c β * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.OrgansII.rate2 e r p c β * case b) → R.burden < p * (1 - p) * β * R.stake case → C.Superior l' l

def E02_74_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e r p c β : ℝ), 0 ≤ e → 0 ≤ p → p ≤ 1 → 0 ≤ c → 0 ≤ β → (1 - p) * c ≤ r → r ≤ 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.OrgansII.rate1 e p c β * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.OrgansII.rate2 e r p c β * case b) → R.burden < p * (1 - p) * β * R.stake case → l' ∈ C.feasible → ¬C.Justified l

def E02_74_c3 : Prop :=
  ∀ (e r p c β : ℝ), 0 ≤ e → 0 ≤ c → (1 - p) * c ≤ r → r ≤ 1 → p * (1 - p) * β ≤ Lex.OrgansII.rate1 e p c β - Lex.OrgansII.rate2 e r p c β

def E02_74_c4 : Prop :=
  ∀ (e p c β : ℝ), 0 < p → p < 1 → β < e * c → Lex.OrgansII.rate1 e p c β < Lex.OrgansII.rate2 e 0 p c β

def E02_74_c5 : Prop :=
  Lex.OrgansII.rate1 (1 / 2) (1 / 2) 1 (1 / 4) < Lex.OrgansII.rate2 (1 / 2) 0 (1 / 2) 1 (1 / 4)

def E02_74_c6 : Prop :=
  ∀ (g d d' P : ℝ), 0 ≤ P → d ≤ d' → g < d * P → g < d' * P

def E02_74 : Prop :=
  E02_74_c1 ∧ E02_74_c2 ∧ E02_74_c3 ∧ E02_74_c4 ∧ E02_74_c5 ∧ E02_74_c6

theorem E02_74_holds : E02_74 := by
  unfold E02_74
  exact ⟨(by unfold E02_74_c1; exact @Lex.OrgansII.clemency_superior), (by unfold E02_74_c2; exact @Lex.OrgansII.single_pardon_not_justified), (by unfold E02_74_c3; exact @Lex.OrgansII.rate_gap_ge), (by unfold E02_74_c4; exact @Lex.OrgansII.board_alone_worse), (by unfold E02_74_c5; exact @Lex.OrgansII.reopening_needed), (by unfold E02_74_c6; exact @Lex.OrgansII.published_deters)⟩

def E02_75_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (h : W.Being), W.actor h → C.selfish s h → ∀ (refuse pardon : C.Action), C.payoffIf l s h refuse < C.payoffIf l s h pardon → C.act l s h ≠ refuse

def E02_75_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (a b : W.Being), (∀ (s : C.State), C.bad s a ↔ C.bad s b) → ∀ (x : W.Being), Lex.Courts.mass C (fun s x => C.bad s a ∧ C.bad s b) x = Lex.Courts.mass C (fun s x => C.bad s a) x

def E02_75_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being), W.actor b → C.selfish s b → ∀ (a a' : C.Action), C.payoffIf l s b a < C.payoffIf l s b a' → C.act l s b ≠ a

def E02_75 : Prop :=
  E02_75_c1 ∧ E02_75_c2 ∧ E02_75_c3

theorem E02_75_holds : E02_75 := by
  unfold E02_75
  exact ⟨(by unfold E02_75_c1; exact @Lex.OrgansII.self_pardon), (by unfold E02_75_c2; exact @Lex.Courts.together_mass), (by unfold E02_75_c3; exact @Lex.Contract.act_ne_of_lt)⟩

def E02_76_c1 : Prop :=
  ∀ (q θ ρ S : ℝ), 0 < q → 0 < θ → 0 < ρ * S → Lex.OrgansII.expSanction q θ ρ S < ρ * S

def E02_76_c2 : Prop :=
  ∀ (q θ ρ S g : ℝ), Lex.OrgansII.expSanction q θ ρ S < g → g < ρ * S → Lex.OrgansII.expSanction q θ ρ S < g ∧ g < ρ * S

def E02_76_c3 : Prop :=
  ∀ (ρ S : ℝ), Lex.OrgansII.expSanction 1 1 ρ S = 0

def E02_76_c4 : Prop :=
  ∀ (θ ρ t f : ℝ), 0 < θ → 0 < t → Lex.Transitions.evadeCost 1 θ ρ t f < t

def E02_76_c5 : Prop :=
  ∀ (θ ρ t f : ℝ), 0 < θ → 0 < t → Lex.Transitions.evadeCost 1 θ ρ t f < t

def E02_76_c6 : Prop :=
  ∀ (p β ρ S : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ β → 0 ≤ ρ * S → Lex.OrgansII.expSanction 1 (p * β) ρ S ≤ Lex.OrgansII.expSanction 1 (p ^ 2 * β) ρ S

def E02_76 : Prop :=
  E02_76_c1 ∧ E02_76_c2 ∧ E02_76_c3 ∧ E02_76_c4 ∧ E02_76_c5 ∧ E02_76_c6

theorem E02_76_holds : E02_76 := by
  unfold E02_76
  exact ⟨(by unfold E02_76_c1; exact @Lex.OrgansII.amnesty_lowers), (by unfold E02_76_c2; exact @Lex.OrgansII.amnesty_undeters), (by unfold E02_76_c3; exact @Lex.OrgansII.discretion_full), (by unfold E02_76_c4; exact @Lex.OrgansII.general_amnesty_unravels), (by unfold E02_76_c5; exact @Lex.Transitions.discretion_unravels), (by unfold E02_76_c6; exact @Lex.OrgansII.board_keeps_deterrence)⟩

def E02_77_c1 : Prop :=
  ∀ (e₀ p β : ℝ), e₀ + p * β - (e₀ + p ^ 2 * β) = p * (1 - p) * β

def E02_77_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ p β : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ β → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + p * β) * case b ∧ Lex.Courts.mass C R.wrong' b = (e₀ + p ^ 2 * β) * case b) → R.burden < p * (1 - p) * β * R.stake case → C.Superior l' l

def E02_77_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (a b : W.Being), (∀ (s : C.State), C.bad s a ↔ C.bad s b) → ∀ (x : W.Being), Lex.Courts.mass C (fun s x => C.bad s a ∧ C.bad s b) x = Lex.Courts.mass C (fun s x => C.bad s a) x

def E02_77 : Prop :=
  E02_77_c1 ∧ E02_77_c2 ∧ E02_77_c3

theorem E02_77_holds : E02_77 := by
  unfold E02_77
  exact ⟨(by unfold E02_77_c1; exact @Lex.OrgansII.contempt_gap), (by unfold E02_77_c2; exact @Lex.OrgansII.court_contempt_superior), (by unfold E02_77_c3; exact @Lex.Courts.together_mass)⟩

def E02_78_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (p δ : ℝ) (k : ℕ), 0 ≤ p → p ≤ 1 → 0 ≤ δ → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (p - Lex.OrgansII.caught p δ k) * case b ∧ Lex.Courts.mass C R.wrong' b = (p - Lex.OrgansII.caught p δ (k + 1)) * case b) → R.burden < p * p ^ k * (1 - p) * δ * R.stake case → C.Superior l' l

def E02_78_c2 : Prop :=
  ∀ (p δ : ℝ) (k : ℕ), Lex.OrgansII.caught p δ (k + 1) - Lex.OrgansII.caught p δ k = p * p ^ k * (1 - p) * δ

def E02_78_c3 : Prop :=
  ∀ (p δ : ℝ), Lex.OrgansII.caught p δ 0 = 0

def E02_78_c4 : Prop :=
  Lex.OrgansII.caught (1 / 2) 1 0 = 0 ∧ Lex.OrgansII.caught (1 / 2) 1 1 = 1 / 4

def E02_78 : Prop :=
  E02_78_c1 ∧ E02_78_c2 ∧ E02_78_c3 ∧ E02_78_c4

theorem E02_78_holds : E02_78 := by
  unfold E02_78
  exact ⟨(by unfold E02_78_c1; exact @Lex.OrgansII.minority_right_superior), (by unfold E02_78_c2; exact @Lex.OrgansII.opener_gap), (by unfold E02_78_c3; exact @Lex.OrgansII.caught_zero), (by unfold E02_78_c4; exact @Lex.OrgansII.fusion_instance)⟩

def E02_79_c1 : Prop :=
  ∀ (ρ ρ' S : ℝ), 0 < S → ρ < ρ' → ρ * S < ρ' * S

def E02_79_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (V : Lex.DueProcess.Verdicts C l l'), V.OffBad → V.Severe → 0 ≤ V.dG → (C.chance V.victim * V.harm - C.chance V.accused * V.pen) * V.dG < C.chance V.accused * V.pen * V.dI → C.Superior l' l

def E02_79_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (V : Lex.DueProcess.Verdicts C l l'), 0 ≤ V.dConv → 0 ≤ V.dHarm → 0 < V.U → C.Superior l' l

def E02_79_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) [inst : DecidableEq E] (T : Lex.DueProcess.Trial C E)
    (φ : ℝ → ℝ) (rF D : Finset E),
    D ⊆ rF →
      D.Nonempty →
        (∀ e ∈ D, T.net φ e < 0) → ∀ᶠ (n : ℕ) in Filter.atTop, C.value n φ (T.law rF) < C.value n φ (T.law (rF \ D))

def E02_79 : Prop :=
  E02_79_c1 ∧ E02_79_c2 ∧ E02_79_c3 ∧ E02_79_c4

theorem E02_79_holds : E02_79 := by
  unfold E02_79
  exact ⟨(by unfold E02_79_c1; exact @Lex.OrgansII.compelled_use_raises), (by unfold E02_79_c2; exact @Lex.DueProcess.Verdicts.silence_superior), (by unfold E02_79_c3; exact @Lex.DueProcess.Verdicts.privilege_superior), (by unfold E02_79_c4; exact @Lex.Evidence.prejudice_exclusion_helps)⟩

def E02_80_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e δ : ℝ) (n : ℕ), 0 ≤ e → 0 ≤ δ → δ ≤ 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = e * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.Regulation.commentErr e δ n * case b) → R.burden < e * (1 - (1 - δ) ^ n) * R.stake case → C.Superior l' l

def E02_80_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l') (case : W.Being → ℝ) (e δ : ℝ) (n : ℕ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = e * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.Regulation.commentErr e δ n * case b) → e * (1 - (1 - δ) ^ n) * R.stake case < R.burden → ¬C.Superior l' l

def E02_80_c3 : Prop :=
  ∀ (e δ : ℝ), 0 < e → 0 < δ → δ < 1 → StrictAnti (Lex.Regulation.commentErr e δ)

def E02_80_c4 : Prop :=
  ∀ (e r e' : ℝ), 0 < e → e ≤ 1 → 0 < r → Lex.Courts.drop (Lex.Courts.errAfter e 0 e') 0 < Lex.Courts.drop (Lex.Courts.errAfter e r e') 0

def E02_80_c5 : Prop :=
  Lex.BadMinority
      (Lex.ThreeActors.Courts3.CD (1 / 8)
        (by norm_num)
        Set.univ) ∧
    (Lex.ThreeActors.Courts3.CD (1 / 8)
          (by norm_num)
          Set.univ).Superior
      1 0

def E02_80 : Prop :=
  E02_80_c1 ∧ E02_80_c2 ∧ E02_80_c3 ∧ E02_80_c4 ∧ E02_80_c5

theorem E02_80_holds : E02_80 := by
  unfold E02_80
  exact ⟨(by unfold E02_80_c1; exact @Lex.Regulation.comment_superior), (by unfold E02_80_c2; exact @Lex.Regulation.comment_not_superior), (by unfold E02_80_c3; exact @Lex.Regulation.commentErr_strictAnti), (by unfold E02_80_c4; exact @Lex.Regulation.record_raises_review), (by unfold E02_80_c5; exact @Lex.Regulation.Models.comment_model)⟩

def E02_81_c1 : Prop :=
  ∀ (θ g : ℝ), 0 < θ → 0 < g → Lex.Regulation.interimLoss θ g < Lex.Regulation.interimLoss 0 g

def E02_81_c2 : Prop :=
  ∀ (θ g D : ℝ), Lex.Regulation.interimLoss θ g < D ↔ g - D < θ * g

def E02_81_c3 : Prop :=
  ∀ (θ g : ℝ), θ < 1 → 0 < g → 0 < Lex.Regulation.interimLoss θ g

def E02_81 : Prop :=
  E02_81_c1 ∧ E02_81_c2 ∧ E02_81_c3

theorem E02_81_holds : E02_81 := by
  unfold E02_81
  exact ⟨(by unfold E02_81_c1; exact @Lex.Regulation.interim_comment_after), (by unfold E02_81_c2; exact @Lex.Regulation.interim_better_iff), (by unfold E02_81_c3; exact @Lex.Regulation.prior_comment_of_no_delay)⟩

def E02_82_c1 : Prop :=
  ∀ (p ε r : ℝ), p + (1 - p) * ε - Lex.Regulation.sameRate p ε r = (1 - p) * ε * r

def E02_82_c2 : Prop :=
  ∀ (p ε r : ℝ), Lex.Regulation.sameRate p ε r - Lex.Regulation.indepRate p ε r = p * (1 - p) * r * (1 - ε)

def E02_82_c3 : Prop :=
  ∀ (p ε r : ℝ), 0 < p → p < 1 → 0 < r → ε < 1 → Lex.Regulation.indepRate p ε r < Lex.Regulation.sameRate p ε r

def E02_82_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (E E' : ℝ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = E * case b ∧ Lex.Courts.mass C R.wrong' b = E' * case b) → E' ≤ E → R.burden < (E - E') * R.stake case → C.Superior l' l

def E02_82_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l') (det : C.State → Prop), (∀ (s : C.State) (b : W.Being), R.wrong' s b ↔ R.wrong s b ∧ ¬det s) → R.Progressive → R.burden < ∑ b ∈ R.parties, C.chance b * R.L b * Lex.Courts.mass C (fun s b => R.wrong s b ∧ det s) b → C.Superior l' l

def E02_82_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (t : ℝ) (l l' : C.Law), (∀ (b : W.Being), Lex.Courts.Separated C t l' l b) → (C.Prefers l l' ↔ ∀ᶠ (T : ℕ) in Filter.atTop, 0 ≤ C.netGain l l' T)

def E02_82_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (m : ℝ), C.Regressive l l' m → (∃ s b, C.welfare l s b < C.welfare l' s b) → ¬C.Superior l l'

def E02_82 : Prop :=
  E02_82_c1 ∧ E02_82_c2 ∧ E02_82_c3 ∧ E02_82_c4 ∧ E02_82_c5 ∧ E02_82_c6 ∧ E02_82_c7

theorem E02_82_holds : E02_82 := by
  unfold E02_82
  exact ⟨(by unfold E02_82_c1; exact @Lex.Regulation.same_review_gain), (by unfold E02_82_c2; exact @Lex.Regulation.same_sub_indep), (by unfold E02_82_c3; exact @Lex.Regulation.indep_lt_same), (by unfold E02_82_c4; exact @Lex.Regulation.central_review_superior), (by unfold E02_82_c5; exact @Lex.Regulation.publish_changes_superior), (by unfold E02_82_c6; exact @Lex.CostBenefit.cba_iff_of_separated), (by unfold E02_82_c7; exact @Lex.Contract.not_superior_of_regressive)⟩

def E02_84_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (o : W.Being), W.actor o → C.selfish s o → ∀ (asRule asGuidance : C.Action) (κ : ℝ), 0 < κ → C.payoffIf l s o asGuidance = C.payoffIf l s o asRule + κ → C.act l s o ≠ asRule

def E02_84_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e δ : ℝ) (n : ℕ), 0 ≤ e → 0 ≤ δ → δ ≤ 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = e * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.Regulation.commentErr e δ n * case b) → R.burden < e * (1 - (1 - δ) ^ n) * R.stake case → C.Superior l' l

def E02_84_c3 : Prop :=
  ∀ (e r e' : ℝ), 0 < e → e ≤ 1 → 0 < r → Lex.Courts.drop (Lex.Courts.errAfter e 0 e') 0 < Lex.Courts.drop (Lex.Courts.errAfter e r e') 0

def E02_84 : Prop :=
  E02_84_c1 ∧ E02_84_c2 ∧ E02_84_c3

theorem E02_84_holds : E02_84 := by
  unfold E02_84
  exact ⟨(by unfold E02_84_c1; exact @Lex.Regulation.label_escape), (by unfold E02_84_c2; exact @Lex.Regulation.comment_superior), (by unfold E02_84_c3; exact @Lex.Regulation.record_raises_review)⟩

def E02_85_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (R : Lex.Accountability.Retention C), (1 + R.μ) * (R.X - R.ρ) < R.V → R.ρ < R.X → C.chance R.holder < R.h * R.χG → R.g₀ - R.h * R.ρ ≤ R.w₀ + R.ρ + R.V → ¬C.Justified R.life

def E02_85_c2 : Prop :=
  ∀ (p μ X V : ℝ), 0 ≤ μ → 0 < V → Min.min (X - (1 - p) * V) (X - V / (1 + μ)) ≤ X - V / (1 + μ) ∧ X - V / (1 + μ) < X

def E02_85_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (R : Lex.Accountability.Retention C) (s : C.State), R.take R.life (C.act R.life s R.holder) = R.X

def E02_85 : Prop :=
  E02_85_c1 ∧ E02_85_c2 ∧ E02_85_c3

theorem E02_85_holds : E02_85 := by
  unfold E02_85
  exact ⟨(by unfold E02_85_c1; exact @Lex.Accountability.Retention.life_not_justified), (by unfold E02_85_c2; exact @Lex.Accountability.elections_beat_life_loss), (by unfold E02_85_c3; exact @Lex.Accountability.Retention.take_life)⟩

def E02_86_c1 : Prop :=
  ∀ (e : ℕ → ℝ) (K : ℕ), 0 < K → (∀ (k : ℕ), K ≤ k → Lex.Adjudication.termErr e K < e k) → ∀ (n : ℕ), Lex.Adjudication.termErr e K < Lex.Adjudication.termErr e (K + n + 1)

def E02_86_c2 : Prop :=
  ∀ (e : ℕ → ℝ) (K : ℕ), 0 < K → (∀ (k : ℕ), K ≤ k → Lex.Adjudication.termErr e K < e k) → ∃ T, 0 < T ∧ T ≤ K ∧ ∀ (T' : ℕ), 0 < T' → Lex.Adjudication.termErr e T ≤ Lex.Adjudication.termErr e T'

def E02_86_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ β : ℝ), 0 ≤ β → e₀ ≤ 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧ Lex.Courts.mass C R.wrong' b = e₀ * case b) → R.burden < β * (1 - e₀) * R.stake case → C.Superior l' l

def E02_86_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ β d T : ℝ), 0 ≤ β → e₀ ≤ 1 → 0 ≤ d → 0 ≤ T → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + β * (1 - e₀) * (d / T)) * case b ∧ Lex.Courts.mass C R.wrong' b = e₀ * case b) → R.burden < β * (1 - e₀) * d / T * R.stake case → C.Superior l' l

def E02_86_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (R : Lex.Accountability.Retention C), (1 + R.μ) * (R.X - R.ρ) < R.V → R.ρ < R.X → C.chance R.holder < R.h * R.χG → R.g₀ - R.h * R.ρ ≤ R.w₀ + R.ρ + R.V → ¬C.Justified R.life

def E02_86 : Prop :=
  E02_86_c1 ∧ E02_86_c2 ∧ E02_86_c3 ∧ E02_86_c4 ∧ E02_86_c5

theorem E02_86_holds : E02_86 := by
  unfold E02_86
  exact ⟨(by unfold E02_86_c1; exact @Lex.Adjudication.longer_term_worse), (by unfold E02_86_c2; exact @Lex.Adjudication.exists_best_term), (by unfold E02_86_c3; exact @Lex.Adjudication.nonrenewable_superior), (by unfold E02_86_c4; exact @Lex.Adjudication.pension_superior), (by unfold E02_86_c5; exact @Lex.Accountability.Retention.life_not_justified)⟩

def E02_87_c1 : Prop :=
  ∀ (σ α E : ℝ), 0 < σ → (E < Lex.Adjudication.electedErr σ α E ↔ E < 1 - α)

def E02_87_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (σ α E : ℝ), 0 ≤ σ → E ≤ 1 - α → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.Adjudication.electedErr σ α E * case b ∧ Lex.Courts.mass C R.wrong' b = E * case b) → R.burden < σ * (1 - α - E) * R.stake case → C.Superior l' l

def E02_87_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W), Lex.BadMinority C → ∀ (j : W.Being), W.actor j → ∀ (σ α : ℝ), 0 < σ → α ≤ 1 / 2 → 1 - Lex.Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) 1 < Lex.Adjudication.electedErr σ α (1 - Lex.Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) 1)

def E02_87_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (j : W.Being), W.actor j → C.selfish s j → ∀ (merits popular : C.Action), C.payoffIf l s j merits < C.payoffIf l s j popular → C.act l s j ≠ merits

def E02_87_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ β p : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ β → e₀ ≤ 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + p * β * (1 - e₀)) * case b ∧ Lex.Courts.mass C R.wrong' b = (e₀ + p ^ 2 * β * (1 - e₀)) * case b) → R.burden < p * (1 - p) * β * (1 - e₀) * R.stake case → C.Superior l' l

open scoped Classical in

def E02_87_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (K : Lex.Control C),
    Lex.Corporations.ControlTogether C K →
      ∀ (a b : W.Being), K.Same a b → (∑ s ∈ C.states, C.prob s * if C.bad s a ∧ C.bad s b then 1 else 0) = C.pBad a

def E02_87_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'),
    R.Progressive →
      ∀ (case : W.Being → ℝ),
        (∀ b ∈ R.parties, 0 ≤ case b) →
          ∀ (e₀ β : ℝ),
            0 ≤ β →
              e₀ ≤ 1 →
                (∀ b ∈ R.parties,
                    Lex.Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
                      Lex.Courts.mass C R.wrong' b = e₀ * case b) →
                  R.burden < β * (1 - e₀) * R.stake case → C.Superior l' l

def E02_87_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (j : W.Being), W.actor j → C.selfish s j → ∀ (merits : C.Action), (∀ (a : C.Action), a ≠ merits → C.payoffIf l s j a < C.payoffIf l s j merits) → C.act l s j = merits

def E02_87 : Prop :=
  E02_87_c1 ∧ E02_87_c2 ∧ E02_87_c3 ∧ E02_87_c4 ∧ E02_87_c5 ∧ E02_87_c6 ∧ E02_87_c7 ∧ E02_87_c8

theorem E02_87_holds : E02_87 := by
  unfold E02_87
  exact ⟨(by unfold E02_87_c1; exact @Lex.Adjudication.review_lowers_iff), (by unfold E02_87_c2; exact @Lex.Adjudication.review_superior), (by unfold E02_87_c3; exact @Lex.Adjudication.review_beats_election_of_badMinority), (by unfold E02_87_c4; exact @Lex.Adjudication.elected_panders), (by unfold E02_87_c5; exact @Lex.Adjudication.concurrence_superior), (by unfold E02_87_c6; exact @Lex.Adjudication.same_control_concur), (by unfold E02_87_c7; exact @Lex.Courts.insulation_superior), (by unfold E02_87_c8; exact @Lex.Courts.merits_of_insulated)⟩

def E02_88_c1 : Prop :=
  ∀ (P : Type) (inst : Fintype P) (inst_1 : DecidableEq P) (st seats : P → ℝ) (c : ℝ), 0 < c → (∀ (p : P), seats p = c * st p) → ∀ (μ : Finset P → ℝ), (∀ (S : Finset P), 0 ≤ μ S) → ∀ (φ : ℝ → ℝ), Monotone φ → ∀ (f : Lex.Majority.Decision P), Lex.Majority.veilValue st μ φ f ≤ Lex.Majority.veilValue st μ φ (Lex.Elections.assembly seats)

def E02_88_c2 : Prop :=
  ∀ (P : Type) (inst : Fintype P) (inst_1 : DecidableEq P) (st seats : P → ℝ) (c : ℝ), 0 < c → (∀ (p : P), seats p = c * st p) → Lex.Majority.IsMajority st (Lex.Elections.assembly seats)

def E02_88_c3 : Prop :=
  Lex.Elections.assembly Lex.Elections.seats2 {0} = Bool.true ∧ Lex.Elections.assembly Lex.Elections.st2 {0} = Bool.false

def E02_88_c4 : Prop :=
  ∀ (μ : Finset (Fin 2) → ℝ), (∀ (S : Finset (Fin 2)), 0 ≤ μ S) → 0 < μ {0} → ∀ (φ : ℝ → ℝ), φ 0 < φ 1 → Lex.Majority.veilValue Lex.Elections.st2 μ φ (Lex.Elections.assembly Lex.Elections.seats2) < Lex.Majority.veilValue Lex.Elections.st2 μ φ (Lex.Elections.assembly Lex.Elections.st2)

def E02_88_c5 : Prop :=
  ∀ (d c : ℕ) (votes : ℕ → ℕ), (c + 1) * Lex.Elections.wonSeats d (2 * c + 1) votes ≤ Lex.Elections.totalVotes d votes

def E02_88_c6 : Prop :=
  ∀ (a c : ℕ) (votes : ℕ → ℕ), a + 1 ≤ Lex.Elections.wonSeats (2 * a + 1) (2 * c + 1) votes → (a + 1) * (c + 1) ≤ Lex.Elections.totalVotes (2 * a + 1) votes

def E02_88_c7 : Prop :=
  (Lex.Elections.wonSeats 3 3 fun i => if i < 2 then 2 else 0) = 2 ∧ (Lex.Elections.totalVotes 3 fun i => if i < 2 then 2 else 0) = 4

def E02_88_c8 : Prop :=
  ¬Lex.Majority.IsMajority Lex.CounterConst.stL (Lex.Elections.assembly Lex.CounterConst.seatsL) ∧
    ∀ (φ : ℝ → ℝ),
      StrictMono φ →
        Lex.Majority.veilValue Lex.CounterConst.stL (fun S => if S = {0} then 1 else 0) φ
            (Lex.Elections.assembly Lex.CounterConst.seatsL) <
          Lex.Majority.veilValue Lex.CounterConst.stL (fun S => if S = {0} then 1 else 0) φ
            (Lex.Majority.majorityOn Lex.CounterConst.stL Finset.univ)

def E02_88 : Prop :=
  E02_88_c1 ∧ E02_88_c2 ∧ E02_88_c3 ∧ E02_88_c4 ∧ E02_88_c5 ∧ E02_88_c6 ∧ E02_88_c7 ∧ E02_88_c8

theorem E02_88_holds : E02_88 := by
  unfold E02_88
  exact ⟨(by unfold E02_88_c1; exact @Lex.Elections.pr_best), (by unfold E02_88_c2; exact @Lex.Elections.assembly_isMajority), (by unfold E02_88_c3; exact @Lex.Elections.minority_wins_seats), (by unfold E02_88_c4; exact @Lex.Elections.disproportional_worse), (by unfold E02_88_c5; exact @Lex.Elections.seats_need_votes), (by unfold E02_88_c6; exact @Lex.Elections.majority_of_seats_needs), (by unfold E02_88_c7; exact @Lex.Elections.district_example), (by unfold E02_88_c8; exact @Lex.CounterConst.art92_whole_seats)⟩

def E02_89_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (D : Lex.Elections.Drawing C l l'), (∀ (s : C.State), ¬D.E s) → ∀ (s₀ : C.State), D.E' s₀ → ∀ (b₀ : W.Being), 0 < D.harm b₀ → C.Superior l l'

def E02_89_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (D : Lex.Elections.Drawing C l l'), Lex.BadMinority C → ∀ (ind inc : W.Being), W.actor ind → W.actor inc → (D.E = fun s => C.bad s ind) → (D.E' = fun s => C.selfish s inc) → ∀ (b₀ : W.Being), 0 < D.harm b₀ → C.Superior l l'

def E02_89_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (D : Lex.Elections.Drawing C l l'), C.chanceOf D.E < C.chanceOf D.E' → ∀ (b₀ : W.Being), 0 < D.harm b₀ → C.Superior l l'

def E02_89_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (D : Lex.Elections.Drawing C l l'), C.chanceOf D.E < C.chanceOf D.E' → ∀ (b₀ : W.Being), 0 < D.harm b₀ → l ∈ C.feasible → ¬C.Justified l'

def E02_89_c5 : Prop :=
  Lex.Elections.Models.drC.Superior 1 0 ∧ Lex.Elections.Models.drC.Superior 2 1 ∧ Lex.Elections.Models.drC.Justified 2

def E02_89_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (K : Lex.Control C) (l : C.Law), C.CheckedC holder K l → ∀ (oE oL : C.Office), (∀ (o' : C.Office), C.checks l o' oE → o' = oL) → ¬K.Same (holder oL) (holder oE) ∧ holder oL ≠ holder oE

def E02_89 : Prop :=
  E02_89_c1 ∧ E02_89_c2 ∧ E02_89_c3 ∧ E02_89_c4 ∧ E02_89_c5 ∧ E02_89_c6

theorem E02_89_holds : E02_89 := by
  unfold E02_89
  exact ⟨(by unfold E02_89_c1; exact @Lex.Elections.Drawing.lot_superior), (by unfold E02_89_c2; exact @Lex.Elections.Drawing.independent_superior), (by unfold E02_89_c3; exact @Lex.Elections.Drawing.superior), (by unfold E02_89_c4; exact @Lex.Elections.Drawing.not_justified), (by unfold E02_89_c5; exact @Lex.Elections.Models.drawing_model), (by unfold E02_89_c6; exact @Lex.Organs.incompatible)⟩

def E02_90_c1 : Prop :=
  ∀ (a a' : Fin 3 → ℕ), Lex.Elections.IsHamilton Lex.Elections.pH 5 a → Lex.Elections.IsHamilton Lex.Elections.pH' 5 a' → Lex.Elections.pH' 1 * Lex.Elections.pH 0 < Lex.Elections.pH' 0 * Lex.Elections.pH 1 ∧ a' 0 < a 0 ∧ a 1 < a' 1

def E02_90_c2 : Prop :=
  (∀ (a a' : Fin 3 → ℕ), Lex.Elections.IsHamilton Lex.Elections.pH 5 a → Lex.Elections.IsHamilton Lex.Elections.pH' 5 a' → a' 0 < a 0 ∧ a 1 < a' 1) ∧ ∀ (a : Fin 4 → ℕ), Lex.Elections.IsDivisor Lex.Elections.webster Lex.Elections.pW a → ∑ i : Fin 4, a i = 6 → ¬Lex.Elections.Quota Lex.Elections.pW 6 a

def E02_90_c3 : Prop :=
  ∀ (ι : Type) (d : ℕ → ℝ), (∀ (k : ℕ), 0 < d k) → Monotone d → ∀ (p p' : ι → ℝ), (∀ (i : ι), 0 ≤ p i) → (∀ (i : ι), 0 ≤ p' i) → ∀ (a a' : ι → ℕ), Lex.Elections.IsDivisor d p a → Lex.Elections.IsDivisor d p' a' → ∀ (i j : ι), p' j * p i < p' i * p j → ¬(a' i < a i ∧ a j < a' j)

def E02_90_c4 : Prop :=
  ∀ (ι : Type) (inst : Fintype ι) (_inst : Nonempty ι) (_inst : DecidableEq ι) (d : ℕ → ℝ), (∀ (k : ℕ), 0 < d k) → Monotone d → ∀ (p : ι → ℝ), (∀ (i : ι), 0 ≤ p i) → ∀ (a : ι → ℕ), Lex.Elections.IsDivisor d p a → ∃ a', Lex.Elections.IsDivisor d p a' ∧ ∑ i : ι, a' i = ∑ i : ι, a i + 1 ∧ ∀ (i : ι), a i ≤ a' i

def E02_90_c5 : Prop :=
  ∀ (ι : Type) (inst : Fintype ι) (_inst : Nonempty ι) (_inst : DecidableEq ι) (d : ℕ → ℝ), (∀ (k : ℕ), 0 < d k) → Monotone d → ∀ (p : ι → ℝ), (∀ (i : ι), 0 ≤ p i) → ∀ (h : ℕ), ∃ a, Lex.Elections.IsDivisor d p a ∧ ∑ i : ι, a i = h

def E02_90_c6 : Prop :=
  ∀ (f : Lex.VotingMath.Method (Fin 4)),
    Lex.VotingMath.SatisfiesQuota f → Lex.VotingMath.NoUnchangedTransfer f → False

def E02_90 : Prop :=
  E02_90_c1 ∧ E02_90_c2 ∧ E02_90_c3 ∧ E02_90_c4 ∧ E02_90_c5 ∧ E02_90_c6

theorem E02_90_holds : E02_90 := by
  unfold E02_90
  exact ⟨(by unfold E02_90_c1; exact @Lex.Elections.hamilton_paradox), (by unfold E02_90_c2; exact @Lex.Elections.quota_or_monotone), (by unfold E02_90_c3; exact @Lex.Elections.divisor_popMonotone), (by unfold E02_90_c4; exact @Lex.Elections.divisor_house_monotone), (by unfold E02_90_c5; exact @Lex.Elections.divisor_exists), (by unfold E02_90_c6; exact @Lex.VotingMath.no_quota_and_monotone)⟩

def E02_91_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lR lA : C.Law) (E E' : Lex.Concentration.Exposure C) (g w : ℝ), E.Gives lR g w → E'.Gives lA g w → ∀ (q c β : ℝ) (m : ℕ), 1 / 2 ≤ q → q ≤ 1 → 0 ≤ c → c ≤ 1 → 1 / 2 < β → E.p = 1 - Lex.Majority.jury q m → E'.p = 1 - (1 - β) * c → w < g → C.Superior lR lA

def E02_91_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (b : W.Being), W.actor b → C.mass < 2 * C.chanceOf fun s => C.selfish s b

def E02_91_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (E E' : Lex.Concentration.Exposure C) (g w g' w' : ℝ), E.Gives l g w → E'.Gives l' g' w' → E.p < E'.p → w < g → g' ≤ g → w' ≤ w → C.Superior l l'

def E02_91_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (task : C.Task) (j : C.Level) (E : Finset W.Being) (l l' : C.Law), l' ∈ C.feasible → l' ∈ C.PaternalismRules I.toLiberties bySurrender irreversible → C.ParetoBetter l' l → l ∉ C.Decision I t bySurrender irreversible task j E

def E02_91 : Prop :=
  E02_91_c1 ∧ E02_91_c2 ∧ E02_91_c3 ∧ E02_91_c4

theorem E02_91_holds : E02_91 := by
  unfold E02_91
  exact ⟨(by unfold E02_91_c1; exact @Lex.Elections.referendum_on_own_stake), (by unfold E02_91_c2; exact @Lex.Contract.selfish_gt_half), (by unfold E02_91_c3; exact @Lex.Concentration.superior_of_error_lt), (by unfold E02_91_c4; exact @Lex.Elections.referendum_bound)⟩

def E02_92_c1 : Prop :=
  ∀ (p q : ℝ) (m : ℕ), Lex.Elections.accForced p q m - Lex.Majority.jury p m = ↑((2 * m + 1).choose m) * p ^ m * (1 - p) ^ m * (q ^ 2 * (1 - p) - (1 - q) ^ 2 * p)

def E02_92_c2 : Prop :=
  ∀ (p q : ℝ), 0 < p → p < 1 → ∀ (m : ℕ), Lex.Majority.jury p m < Lex.Elections.accForced p q m ↔ (1 - q) ^ 2 * p < q ^ 2 * (1 - p)

def E02_92_c3 : Prop :=
  ∀ (p q : ℝ), 1 / 2 < p → p < 1 → q ≤ 1 / 2 → ∀ (m : ℕ), Lex.Elections.accForced p q m < Lex.Majority.jury p m

def E02_92_c4 : Prop :=
  ∀ (m : ℕ), Lex.Elections.accForced (9 / 10) (3 / 5) m < Lex.Majority.jury (9 / 10) m

def E02_92_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lV lF : C.Law) (E E' : Lex.Concentration.Exposure C) (g w g' w' : ℝ), E.Gives lV g w → E'.Gives lF g' w' → ∀ (p q : ℝ) (m : ℕ), 1 / 2 < p → p < 1 → q ≤ 1 / 2 → E.p = 1 - Lex.Majority.jury p m → E'.p = 1 - Lex.Elections.accForced p q m → w < g → g' ≤ g → w' ≤ w → C.Superior lV lF

def E02_92_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lV lF : C.Law) (E E' : Lex.Concentration.Exposure C) (g w g' w' : ℝ), E.Gives lV g w → E'.Gives lF g' w' → ∀ (p q : ℝ) (m : ℕ), 1 / 2 < p → p < 1 → q ≤ 1 / 2 → E.p = 1 - Lex.Majority.jury p m → E'.p = 1 - Lex.Elections.accForced p q m → w < g → g' ≤ g → w' ≤ w → lV ∈ C.feasible → ¬C.Justified lF

def E02_92 : Prop :=
  E02_92_c1 ∧ E02_92_c2 ∧ E02_92_c3 ∧ E02_92_c4 ∧ E02_92_c5 ∧ E02_92_c6

theorem E02_92_holds : E02_92 := by
  unfold E02_92
  exact ⟨(by unfold E02_92_c1; exact @Lex.Elections.forced_sub), (by unfold E02_92_c2; exact @Lex.Elections.forced_raises_iff), (by unfold E02_92_c3; exact @Lex.Elections.forced_uninformed_lowers), (by unfold E02_92_c4; exact @Lex.Elections.forced_slightly_informed_lowers), (by unfold E02_92_c5; exact @Lex.Elections.voluntary_superior), (by unfold E02_92_c6; exact @Lex.Elections.compulsory_not_justified)⟩

def E02_93_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lP lM : C.Law) (R : Lex.Courts.Reform C lP lM), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (eP eM β : ℝ), eM ≤ eP → eP ≤ 1 → 0 ≤ β → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (eP + β * (1 - eP)) * case b ∧ Lex.Courts.mass C R.wrong' b = eM * case b) → R.burden < (eP + β * (1 - eP) - eM) * R.stake case → C.Superior lM lP

def E02_93_c2 : Prop :=
  ∀ (ι : Type) (S : Finset ι) (hS : S.Nonempty) (e w : ι → ℝ), (∀ i ∈ S, 0 ≤ w i) → ∑ i ∈ S, w i = 1 → S.inf' hS e ≤ ∑ i ∈ S, w i * e i

def E02_93_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (o : W.Being), W.actor o → C.selfish s o → ∀ (merits forParty : C.Action), C.payoffIf l s o merits < C.payoffIf l s o forParty → C.act l s o ≠ merits

def E02_93_c4 : Prop :=
  ∀ (e β : ℝ), e ≤ 1 → 0 ≤ β → e ≤ e + β * (1 - e)

def E02_93_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (o : W.Being), W.actor o → C.selfish s o → ∀ (merits : C.Action), (∀ (a : C.Action), a ≠ merits → C.payoffIf l s o a < C.payoffIf l s o merits) → C.act l s o = merits

def E02_93_c6 : Prop :=
  (Lex.ThreeActors.Courts3.CD (1 / 8) (by norm_num) Set.univ).Superior 1 0

def E02_93_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'),
    R.Progressive →
      ∀ (case : W.Being → ℝ),
        (∀ b ∈ R.parties, 0 ≤ case b) →
          ∀ (e₀ β : ℝ),
            0 ≤ β →
              e₀ ≤ 1 →
                (∀ b ∈ R.parties,
                    Lex.Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
                      Lex.Courts.mass C R.wrong' b = e₀ * case b) →
                  R.burden < β * (1 - e₀) * R.stake case → C.Superior l' l

def E02_93 : Prop :=
  E02_93_c1 ∧ E02_93_c2 ∧ E02_93_c3 ∧ E02_93_c4 ∧ E02_93_c5 ∧ E02_93_c6 ∧ E02_93_c7

theorem E02_93_holds : E02_93 := by
  unfold E02_93
  exact ⟨(by unfold E02_93_c1; exact @Lex.Administration.merit_superior), (by unfold E02_93_c2; exact @Lex.Administration.merit_le_patronage), (by unfold E02_93_c3; exact @Lex.Administration.dependent_official), (by unfold E02_93_c4; exact @Lex.Administration.patronage_rate_ge), (by unfold E02_93_c5; exact @Lex.Administration.neutral_official_on_merits), (by unfold E02_93_c6; exact @Lex.Administration.Models.merit_model), (by unfold E02_93_c7; exact @Lex.Courts.insulation_superior)⟩

def E02_94_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (o : W.Being), W.actor o → C.selfish s o → ∀ (merits : C.Action), (∀ (a : C.Action), a ≠ merits → C.payoffIf l s o a < C.payoffIf l s o merits) → C.act l s o = merits

def E02_94_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law), Lex.Freedom.Sovereign C compt lift → ∀ (l : C.Law), C.Justified l → C.ExAnteFreedom compt lift l

def E02_94 : Prop :=
  E02_94_c1 ∧ E02_94_c2

theorem E02_94_holds : E02_94 := by
  unfold E02_94
  exact ⟨(by unfold E02_94_c1; exact @Lex.Administration.neutral_official_on_merits), (by unfold E02_94_c2; exact @Lex.Freedom.exAnteFreedom_of_justified)⟩

def E02_95_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lB lL : C.Law), C.TU G → lL ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lB s b ≤ C.welfare lL s b) → ∀ (base : C.State → ℝ) (a b c q : ℝ), 0 < b → q ≠ (a - c) / b → (∀ (s : C.State), C.total G lB s = base s + Lex.Administration.nSurplus a b c q) → (∀ (s : C.State), C.total G lL s = base s + Lex.Administration.nSurplus a b c ((a - c) / b)) → ¬C.Justified lB

def E02_95_c2 : Prop :=
  ∀ (a b c : ℝ), 0 < b → c < a → (a - c) / b < 2 * ((a - c) / b) ∧ Lex.Administration.nSurplus a b c (2 * ((a - c) / b)) = 0 ∧ Lex.Administration.nSurplus a b c ((a - c) / b) = (a - c) ^ 2 / (2 * b) ∧ 0 < (a - c) ^ 2 / (2 * b)

def E02_95_c3 : Prop :=
  ∀ (a b c : ℝ), 0 < b → c ≤ a → a ≤ 2 * c → ∀ (q : ℝ), 0 ≤ q → c * q ≤ Lex.Administration.nBen a b q → Lex.Administration.nBen a b q ≤ Lex.Administration.nBen a b (2 * ((a - c) / b))

def E02_95_c4 : Prop :=
  ∀ (a b c : ℝ), 0 < b → Lex.Administration.nSurplus a b c (2 * ((a - c) / b)) = 0

def E02_95_c5 : Prop :=
  ∀ (a b c : ℝ), 0 < b → 0 < c → (a - c) / b < a / b ∧ Lex.Administration.nSurplus a b c (a / b) < Lex.Administration.nSurplus a b c ((a - c) / b)

def E02_95_c6 : Prop :=
  ∀ (a b c q : ℝ), 0 < b → c ≤ a → 0 ≤ q → c * q ≤ Lex.Administration.nBen a b q → q ≤ 2 * ((a - c) / b)

def E02_95_c7 : Prop :=
  ∀ (a b c q : ℝ), 0 < b → q ≠ (a - c) / b → Lex.Administration.nSurplus a b c q < Lex.Administration.nSurplus a b c ((a - c) / b)

def E02_95 : Prop :=
  E02_95_c1 ∧ E02_95_c2 ∧ E02_95_c3 ∧ E02_95_c4 ∧ E02_95_c5 ∧ E02_95_c6 ∧ E02_95_c7

theorem E02_95_holds : E02_95 := by
  unfold E02_95
  exact ⟨(by unfold E02_95_c1; exact @Lex.Administration.bureau_budget_not_justified), (by unfold E02_95_c2; exact @Lex.Administration.niskanen), (by unfold E02_95_c3; exact @Lex.Administration.niskanen_budget_max), (by unfold E02_95_c4; exact @Lex.Administration.niskanen_surplus_zero), (by unfold E02_95_c5; exact @Lex.Administration.niskanen_demand), (by unfold E02_95_c6; exact @Lex.Administration.niskanen_feasible_le), (by unfold E02_95_c7; exact @Lex.Administration.nSurplus_lt)⟩

def E02_96_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lR : C.Law) (o d : W.Being) (E : C.State → Prop) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ), C.Derogation lD lR o d E G A hon → ∀ (lo hi : ℝ), C.Banded lD lR lo hi → lo < hi → C.honestE o E hon < C.abuseMass o d E * A → C.Superior lR lD

def E02_96_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (o d : W.Being) (E : C.State → Prop), C.BadTogether o d → C.abuseMass o d E = C.pBad o

open scoped Classical in

def E02_96_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lR : C.Law) (o d : W.Being) (E : C.State → Prop) (G : Finset W.Being)
    (A : ℝ) (hon : C.State → ℝ),
    C.Derogation lD lR o d E G A hon → C.BadTogether o d → C.Exception lD lR o G A fun s => if E s then hon s else 0

def E02_96_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lR : C.Law) (o d : W.Being) (E : C.State → Prop) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ), C.Derogation lD lR o d E G A hon → C.BadTogether o d → (∀ (s : C.State), ¬C.bad s o → 0 ≤ hon s) → ∀ (lo hi : ℝ), C.Banded lD lR lo hi → lo < hi → C.honestTotal o hon < C.pBad o * A → C.Superior lR lD

open scoped Classical in

def E02_96_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lR : C.Law) (o d : W.Being) (E : C.State → Prop) (G : Finset W.Being)
    (A : ℝ) (hon : C.State → ℝ),
    C.Derogation lD lR o d E G A hon →
      C.BadTogether o d →
        ∀ (lo hi : ℝ),
          C.Banded lD lR lo hi →
            lo < hi →
              ∀ (hh : ℝ),
                (∀ (s : C.State), ¬C.bad s o → (if E s then hon s else 0) ≤ hh) →
                  0 ≤ hh → 0 < A → hh / (hh + A) < C.pBad o / C.mass → C.Superior lR lD

open scoped Classical in

def E02_96_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (o d : W.Being) (E : C.State → Prop),
    C.abuseMass o d E ≤
      ∑ s ∈ C.states with C.bad s o ∧ E s, C.prob s + ∑ s ∈ C.states with C.bad s o ∧ C.bad s d, C.prob s

def E02_96_c7 : Prop :=
  ∀ (p θ G H : ℝ), Lex.NationalSecurity.renewed p θ G H - Lex.NationalSecurity.solo p G H = p * (1 - p) * (1 - θ) * (H - G)

def E02_96_c8 : Prop :=
  ∀ (p θ G H : ℝ), 0 < p → p < 1 → θ < 1 → (Lex.NationalSecurity.solo p G H < Lex.NationalSecurity.renewed p θ G H ↔ G < H)

def E02_96_c9 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (R : Lex.TermsEmergencies.Renewal C), C.EqualBadChance → (C.Superior R.renewed R.solo ↔ R.G ≤ R.H)

def E02_96_c10 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (R : Lex.ExportRenewal.RenewalCost C), C.EqualBadChance → (∀ (s : C.State), C.bad s R.exec → ¬C.bad s R.leg) → ∀ (κ : ℝ), (∀ b ∈ R.S, R.cost b = κ * R.scale b) → (C.Superior R.concur R.solo ↔ Lex.ExportRenewal.RenewalCost.totalW C * κ ≤ R.q * (1 - R.θ) * (R.H - R.G))

def E02_96_c11 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (R : Lex.ExportRenewal.RenewalCost C), C.EqualBadChance → (∃ s, C.bad s R.exec ∧ C.bad s R.leg) → ∀ (κ : ℝ), 0 ≤ κ → (∀ b ∈ R.S, R.cost b = κ * R.scale b) → (C.Superior R.concur R.solo ↔ κ = 0 ∧ R.G ≤ R.H)

def E02_96 : Prop :=
  E02_96_c1 ∧ E02_96_c2 ∧ E02_96_c3 ∧ E02_96_c4 ∧ E02_96_c5 ∧ E02_96_c6 ∧ E02_96_c7 ∧ E02_96_c8 ∧ E02_96_c9 ∧ E02_96_c10 ∧ E02_96_c11

theorem E02_96_holds : E02_96 := by
  unfold E02_96
  exact ⟨(by unfold E02_96_c1; exact @Lex.Contract.Derogation.rule_superior), (by unfold E02_96_c2; exact @Lex.Contract.abuseMass_of_together), (by unfold E02_96_c3; exact @Lex.Contract.Derogation.toException), (by unfold E02_96_c4; exact @Lex.Contract.Derogation.rule_superior_of_standard), (by unfold E02_96_c5; exact @Lex.Contract.Derogation.rule_superior_above_bound), (by unfold E02_96_c6; exact @Lex.Contract.abuseMass_le_union), (by unfold E02_96_c7; exact @Lex.NationalSecurity.renewed_sub_solo), (by unfold E02_96_c8; exact @Lex.NationalSecurity.renewal_pays_iff), (by unfold E02_96_c9; exact @Lex.TermsEmergencies.Renewal.superior_iff), (by unfold E02_96_c10; exact @Lex.ExportRenewal.RenewalCost.superior_iff_of_no_joint), (by unfold E02_96_c11; exact @Lex.ExportRenewal.RenewalCost.superior_iff_of_joint)⟩

def E02_97_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (M : Lex.TermsEmergencies.Sunset C), 0 ≤ M.A → ∀ (D : ℝ), M.Dstar < D → C.Superior (M.law M.Dstar) (M.law D)

def E02_97_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (M : Lex.TermsEmergencies.Sunset C), C.feasible = M.law '' Set.Ici 0 → 0 ≤ M.A → ∀ (D : ℝ), 0 ≤ D → (C.Justified (M.law D) ↔ D ≤ M.Dstar)

def E02_97_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (M : Lex.TermsEmergencies.Sunset C), M.A ≤ 0 → ∀ (D : ℝ), 0 < D → C.Superior (M.law 0) (M.law D)

def E02_97_c4 : Prop :=
  ∀ (A K D : ℝ), 0 < K → D ≠ A / K → Lex.Accountability.emValue A K D < Lex.Accountability.emValue A K (A / K)

def E02_97_c5 : Prop :=
  ∀ (A K : ℝ), 0 < K → ∀ (D : ℝ), Lex.Accountability.emValue A K D ≤ Lex.Accountability.emValue A K (A / K)

def E02_97_c6 : Prop :=
  ∀ (A K D : ℝ), 0 < K → 0 < D → 2 * A / K < D → Lex.Accountability.emValue A K D < 0

def E02_97_c7 : Prop :=
  ∀ (p H c : ℝ), Lex.Accountability.renewLoss p H c 1 < Lex.Accountability.renewLoss p H c 0 ↔ c < p * (1 - p) * H

def E02_97 : Prop :=
  E02_97_c1 ∧ E02_97_c2 ∧ E02_97_c3 ∧ E02_97_c4 ∧ E02_97_c5 ∧ E02_97_c6 ∧ E02_97_c7

theorem E02_97_holds : E02_97 := by
  unfold E02_97
  exact ⟨(by unfold E02_97_c1; exact @Lex.TermsEmergencies.Sunset.sunset_superior), (by unfold E02_97_c2; exact @Lex.TermsEmergencies.Sunset.justified_iff), (by unfold E02_97_c3; exact @Lex.TermsEmergencies.Sunset.none_superior), (by unfold E02_97_c4; exact @Lex.Accountability.sunset_strict), (by unfold E02_97_c5; exact @Lex.Accountability.sunset_optimal), (by unfold E02_97_c6; exact @Lex.Accountability.too_long_harmful), (by unfold E02_97_c7; exact @Lex.Accountability.renew_by_other_iff)⟩

def E02_98_c1 : Prop :=
  ∀ (q ρ t A : ℝ), 0 < q → 0 < A → ρ * t < 1 → q * (ρ * t * A) < q * A

def E02_98_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (H R : Finset W.Being) (lP lT : C.Law) (σ : ℝ), (∀ (s : C.State), ∀ b ∈ H, b ∉ R → C.welfare lP s b = C.welfare lT s b - σ) → (∀ (s : C.State) (b : W.Being), b ∉ H ∨ b ∈ R → C.welfare lP s b = C.welfare lT s b) → 0 < σ → (∃ b ∈ H, b ∉ R) → lT ∈ C.feasible → C.Superior lT lP ∧ ¬C.Justified lP

def E02_98 : Prop :=
  E02_98_c1 ∧ E02_98_c2

theorem E02_98_holds : E02_98 := by
  unfold E02_98
  exact ⟨(by unfold E02_98_c1; exact @Lex.NationalSecurity.freeze_lt_confiscation), (by unfold E02_98_c2; exact @Lex.Peace.targeted_sanctions_superior)⟩

def E02_99_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (k t : W.Being) (lI lP : C.Law), C.Harms k t lI lP → W.actor k → lP ∈ C.feasible → C.Superior lP lI ∧ ¬C.Justified lI

def E02_99 : Prop :=
  E02_99_c1

theorem E02_99_holds : E02_99 := by
  unfold E02_99
  exact (by unfold E02_99_c1; exact @Lex.Defence.internal_use_not_justified)

def E02_100_c1 : Prop :=
  ∀ (p θ aR H : ℝ), 0 < p → p < 1 → θ < 1 → (Lex.Peace.ivalue p aR H < Lex.Defence.expost p θ aR H ↔ aR < H)

def E02_100_c2 : Prop :=
  ∀ (p θ aR H D : ℝ), Lex.Defence.expost p θ aR H < Lex.Defence.prior p aR H D ↔ D < p * (1 - p) * θ * (H - aR)

def E02_100_c3 : Prop :=
  ∀ (p θ aR H : ℝ), Lex.Defence.expost p θ aR H - Lex.Peace.ivalue p aR H = p * (1 - p) * (1 - θ) * (H - aR)

def E02_100_c4 : Prop :=
  ∀ (p θ aR H D : ℝ), Lex.Defence.prior p aR H D - Lex.Defence.expost p θ aR H = p * (1 - p) * θ * (H - aR) - D

def E02_100_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (K : Lex.Control C) (l : C.Law), C.Justified l → Lex.Checks.CheckPremiseC C holder K → ∀ (a : C.Act), C.coercive a → ∃ o o', ¬K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a

def E02_100_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (K : Lex.Control C) (l : C.Law), C.CheckedC holder K l → ∀ (a : C.Act), C.coercive a → ∀ (oE oL : C.Office), (∀ o ∈ C.needs l a, o = oE ∨ o = oL) → ¬K.Same (holder oE) (holder oL)

def E02_100_c7 : Prop :=
  ∀ (p θ aR H D : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ θ → 0 ≤ aR → p * (1 - p) * θ * H ≤ D → Lex.Defence.prior p aR H D ≤ Lex.Defence.expost p θ aR H

def E02_100 : Prop :=
  E02_100_c1 ∧ E02_100_c2 ∧ E02_100_c3 ∧ E02_100_c4 ∧ E02_100_c5 ∧ E02_100_c6 ∧ E02_100_c7

theorem E02_100_holds : E02_100 := by
  unfold E02_100
  exact ⟨(by unfold E02_100_c1; exact @Lex.Defence.expost_beats_solo_iff), (by unfold E02_100_c2; exact @Lex.Defence.prior_beats_expost_iff), (by unfold E02_100_c3; exact @Lex.Defence.expost_sub_solo), (by unfold E02_100_c4; exact @Lex.Defence.prior_sub_expost), (by unfold E02_100_c5; exact @Lex.Defence.deployment_concurrence), (by unfold E02_100_c6; exact @Lex.Defence.deployment_two_offices), (by unfold E02_100_c7; exact @Lex.Defence.immediate_defence_expost)⟩

def E02_101_c1 : Prop :=
  ∀ (ι : Type) (_inst : DecidableEq ι) (S : Finset ι) (π : ι → ℝ), (∀ i ∈ S, 0 ≤ π i) → (∀ i ∈ S, π i ≤ 1) → ∀ (j : ι), j ∈ S → ∀ (k : ℝ), k ≤ 1 → k * ∏ i ∈ S, π i ≤ π j

def E02_101_c2 : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Finset ι) (π : ι → ℝ),
    (∀ i ∈ S, 0 ≤ π i) →
      (∀ i ∈ S, π i ≤ 1) →
        ∀ j ∈ S,
          ∀ (k g k' : ℝ),
            k ≤ 1 → 0 < g + k' → π j < g / (g + k') → 0 < Lex.International.attackGain (k * ∏ i ∈ S, π i) g k'

def E02_101_c3 : Prop :=
  ∀ (ι : Type) (S : Finset ι) (π : ι → ℝ),
    (∀ i ∈ S, 0 ≤ π i) →
      (∀ i ∈ S, π i ≤ 1) →
        ∀ (p : ℝ), 0 < p → p < 1 / 2 → (1 - Lex.Majority.maj3 p) * ∏ i ∈ S, π i ≤ 1 - Lex.Majority.maj3 p

def E02_101_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (κ : Lex.Domain → ℝ) (l : C.Law), C.Deconcentrated κ l → ∀ (F : ℝ), κ Lex.Domain.force < F → ∀ (s : C.State) (x : W.Being ⊕ W.Entity), C.power l s Lex.Domain.force x < F

def E02_101_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (κ : Lex.Domain → ℝ) (l : C.Law), C.Deconcentrated κ l → ∀ (s : C.State) (S : Finset (W.Being ⊕ W.Entity)) (F : ℝ), F ≤ ∑ x ∈ S, C.power l s Lex.Domain.force x → F ≤ ↑S.card * κ Lex.Domain.force

def E02_101_c6 : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 / 2 → 1 - p < 1 - Lex.Majority.maj3 p

def E02_101_c7 : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Finset ι) (π : ι → ℝ),
    (∀ i ∈ S, 0 ≤ π i) → (∀ i ∈ S, π i ≤ 1) → ∀ j ∈ S, ∏ i ∈ S, π i ≤ π j

def E02_101 : Prop :=
  E02_101_c1 ∧ E02_101_c2 ∧ E02_101_c3 ∧ E02_101_c4 ∧ E02_101_c5 ∧ E02_101_c6 ∧ E02_101_c7

theorem E02_101_holds : E02_101 := by
  unfold E02_101
  exact ⟨(by unfold E02_101_c1; exact @Lex.Defence.national_vetoes_coalition), (by unfold E02_101_c2; exact @Lex.Defence.national_vetoes_undeter), (by unfold E02_101_c3; exact @Lex.Defence.accession_more_credible), (by unfold E02_101_c4; exact @Lex.Peace.single_cannot), (by unfold E02_101_c5; exact @Lex.Peace.pool_needs), (by unfold E02_101_c6; exact @Lex.Peace.pooled_more_credible), (by unfold E02_101_c7; exact @Lex.Peace.volunteers_less_credible)⟩

def E02_102_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (k t : W.Being) (lG lR : C.Law), C.Harms k t lG lR → W.actor k → lR ∈ C.feasible → C.Superior lR lG ∧ ¬C.Justified lG

def E02_102_c2 : Prop :=
  ∀ (μ R q ρ P : ℝ), ρ ≤ 1 → μ ≤ 1 → 0 ≤ q → 0 ≤ P → Lex.Defence.rvalue μ R q 1 P ≤ Lex.Defence.rvalue μ R q ρ P

def E02_102_c3 : Prop :=
  ∀ (R q ρ P : ℝ), 0 ≤ q → 0 ≤ ρ → 0 ≤ P → Lex.Defence.rvalue 0 R q ρ P ≤ 0

def E02_102 : Prop :=
  E02_102_c1 ∧ E02_102_c2 ∧ E02_102_c3

theorem E02_102_holds : E02_102 := by
  unfold E02_102
  exact ⟨(by unfold E02_102_c1; exact @Lex.Defence.broad_right_not_justified), (by unfold E02_102_c2; exact @Lex.Defence.lastResort_ge_broad), (by unfold E02_102_c3; exact @Lex.Defence.no_capture_no_gain)⟩

def E02_103_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lR : C.Law) (captured : C.State → Prop) (u v : C.State → W.Being), Lex.Defence.LastResort C lN lR captured u v → lR ∈ C.feasible → C.Superior lR lN ∧ ¬C.Justified lN

def E02_103_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lR : C.Law) (captured : C.State → Prop) (u v : C.State → W.Being), Lex.Defence.LastResort C lN lR captured u v → C.PairShift lN lR u v

def E02_103_c3 : Prop :=
  ∀ (μ R q P : ℝ), 0 < μ * R → 0 < Lex.Defence.rvalue μ R q 0 P

def E02_103_c4 : Prop :=
  (Lex.Defence.LastResort (Lex.Worlds.Tab3.mk3 (Fin 3) Lex.Defence.Models.wR Lex.Defence.Models.wR_le) 0 1 (fun s => s = 0) (fun s => s) fun s => s + 1) ∧ (Lex.Worlds.Tab3.mk3 (Fin 3) Lex.Defence.Models.wR Lex.Defence.Models.wR_le).Harms 1 2 2 1 ∧ (Lex.Worlds.Tab3.mk3 (Fin 3) Lex.Defence.Models.wR Lex.Defence.Models.wR_le).Justified 1 ∧ ¬(Lex.Worlds.Tab3.mk3 (Fin 3) Lex.Defence.Models.wR Lex.Defence.Models.wR_le).Justified 0 ∧ ¬(Lex.Worlds.Tab3.mk3 (Fin 3) Lex.Defence.Models.wR Lex.Defence.Models.wR_le).Justified 2

def E02_103 : Prop :=
  E02_103_c1 ∧ E02_103_c2 ∧ E02_103_c3 ∧ E02_103_c4

theorem E02_103_holds : E02_103 := by
  unfold E02_103
  exact ⟨(by unfold E02_103_c1; exact @Lex.Defence.resistance_superior), (by unfold E02_103_c2; exact @Lex.Defence.LastResort.toPairShift), (by unfold E02_103_c3; exact @Lex.Defence.reviewed_pays), (by unfold E02_103_c4; exact @Lex.Defence.Models.resistance_model)⟩

def E02_104_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lA : C.Law) (pay sol : C.State → W.Being), C.PairShift lS lA pay sol → lA ∈ C.feasible → C.Superior lA lS ∧ ¬C.Justified lS

def E02_104 : Prop :=
  E02_104_c1

theorem E02_104_holds : E02_104 := by
  unfold E02_104
  exact (by unfold E02_104_c1; exact @Lex.Defence.forceStrike_not_justified)

def E02_105_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop), Lex.Subsidiarity.Reassign C move can → Lex.Subsidiarity.DevolutionC C move can → ∀ (l : C.Law), l ∈ C.feasible → ∀ (t : C.Task) (j k : C.Level), C.smaller j k → C.Capable move can j t → can k t → ∀ (l' : C.Law), C.OperatesAs l' (move l t k) → ¬C.Justified l'

def E02_105_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop), Lex.Subsidiarity.DevolutionC C move can → ∀ (l : C.Law), l ∈ C.feasible → ∀ (t : C.Task) (j k : C.Level), C.smaller j k → C.Capable move can j t → can k t → C.Superior (move l t j) (move l t k)

def E02_105_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop), Lex.Subsidiarity.Reassign C move can → Lex.Subsidiarity.DevolutionC C move can → Lex.Subsidiarity.UnableC C move can → ∀ (l : C.Law), C.Justified l → ∀ (t : C.Task), (∀ (k : C.Level), C.smaller (C.assigned l t) k → can k t → ∀ (l' : C.Law), C.OperatesAs l' (move l t k) → ¬C.Justified l') ∧ ∀ (j : C.Level), C.smaller j (C.assigned l t) → can j t → ∀ (l' : C.Law), C.OperatesAs l' (move l t j) → ¬C.Justified l'

def E02_105_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law), C.Justified l → l' ∈ C.feasible → C.OperatesAs l' l → C.Justified l'

def E02_105_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop), Lex.Subsidiarity.Reassign C move can → Lex.Subsidiarity.UnableC C move can → ∀ (l : C.Law), l ∈ C.feasible → C.SubsidiaryCapable move can l → ∀ (t : C.Task) (j : C.Level), C.smaller j (C.assigned l t) → can j t → ∀ (l' : C.Law), C.OperatesAs l' (move l t j) → ¬C.Justified l'

def E02_105_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop), Lex.Subsidiarity.Reassign C move can → Lex.Subsidiarity.UnableC C move can → ∀ (l : C.Law), l ∈ C.feasible → ∀ (t : C.Task) (j : C.Level), can j t → ¬C.Capable move can j t → ∀ (l' : C.Law), C.OperatesAs l' (move l t j) → ¬C.Justified l'

def E02_105 : Prop :=
  E02_105_c1 ∧ E02_105_c2 ∧ E02_105_c3 ∧ E02_105_c4 ∧ E02_105_c5 ∧ E02_105_c6

theorem E02_105_holds : E02_105 := by
  unfold E02_105
  exact ⟨(by unfold E02_105_c1; exact @Lex.FederalCourts.overreach_not_justified), (by unfold E02_105_c2; exact @Lex.FederalCourts.overreach_superior), (by unfold E02_105_c3; exact @Lex.FederalCourts.supremacy_within_task), (by unfold E02_105_c4; exact @Lex.FederalCourts.taskBound_justified), (by unfold E02_105_c5; exact @Lex.FederalCourts.lower_yields_within_task), (by unfold E02_105_c6; exact @Lex.FederalCourts.nullification_not_justified)⟩

def E02_106_c1 : Prop :=
  ∀ (μ e₀ β : ℝ), Lex.FederalCourts.driftDep μ e₀ β - Lex.FederalCourts.driftInd μ e₀ = (1 - μ) * β * (1 - e₀)

def E02_106_c2 : Prop :=
  ∀ (μ e₀ β : ℝ), μ < 1 → 0 < β → e₀ < 1 → Filter.Tendsto (β := ℝ) (fun (n : ℕ) => ↑n * (Lex.FederalCourts.driftDep μ e₀ β - Lex.FederalCourts.driftInd μ e₀)) Filter.atTop Filter.atTop

def E02_106_c3 : Prop :=
  ∀ (p : ℝ), p - p ^ 2 = p * (1 - p)

def E02_106_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being), W.actor b → C.selfish s b → ∀ (a a' : C.Action), C.payoffIf l s b a < C.payoffIf l s b a' → C.act l s b ≠ a

def E02_106_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'),
    R.Progressive →
      ∀ (case : W.Being → ℝ),
        (∀ b ∈ R.parties, 0 ≤ case b) →
          ∀ (e₀ β : ℝ),
            0 ≤ β →
              e₀ ≤ 1 →
                (∀ b ∈ R.parties,
                    Lex.Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
                      Lex.Courts.mass C R.wrong' b = e₀ * case b) →
                  R.burden < β * (1 - e₀) * R.stake case → C.Superior l' l

def E02_106 : Prop :=
  E02_106_c1 ∧ E02_106_c2 ∧ E02_106_c3 ∧ E02_106_c4 ∧ E02_106_c5

theorem E02_106_holds : E02_106 := by
  unfold E02_106
  exact ⟨(by unfold E02_106_c1; exact @Lex.FederalCourts.drift_gap), (by unfold E02_106_c2; exact @Lex.FederalCourts.drift_unbounded), (by unfold E02_106_c3; exact @Lex.FederalCourts.bilateral_gap), (by unfold E02_106_c4; exact @Lex.Contract.act_ne_of_lt), (by unfold E02_106_c5; exact @Lex.Courts.insulation_superior)⟩

def E02_107_c1 : Prop :=
  ∀ (K : Type) (Q : Lex.Elections.Council K) (b : ℝ), (∀ (k : K), Q.beta k = b) → ∀ (k k' : K), Q.m k < Q.m k' → Q.power k' < Q.power k

def E02_107_c2 : Prop :=
  ∀ (K : Type) (Q : Lex.Elections.Council K) (c : ℝ), 0 < c → (∀ (k : K), Q.beta k = c * (2 * ↑(Q.m k) + 1)) → ∀ (k k' : K), Q.m k < Q.m k' → Q.power k < Q.power k'

def E02_107_c3 : Prop :=
  ∀ (K : Type) (Q : Lex.Elections.Council K) (_inst : Nonempty K), (∀ (k k' : K), Q.power k = Q.power k') ↔ ∃ c, 0 < c ∧ ∀ (k : K), Q.beta k = c / Lex.Elections.psi (Q.m k)

def E02_107_c4 : Prop :=
  ∀ (K : Type) (Q : Lex.Elections.Council K) (c : ℝ), (∀ (k : K), Q.beta k = c / Lex.Elections.psi (Q.m k)) → ∀ (k : K), c ^ 2 * (3 * ↑(Q.m k) + 1) ≤ Q.beta k ^ 2 ∧ (1 ≤ Q.m k → Q.beta k ^ 2 ≤ c ^ 2 * (4 * ↑(Q.m k)))

def E02_107_c5 : Prop :=
  Filter.Tendsto (fun (m : ℕ) => √↑m * Lex.Elections.psi m) Filter.atTop (nhds (1 / √Real.pi))

def E02_107_c6 : Prop :=
  ∀ (V : Type) (inst : Fintype V) (inst_1 : DecidableEq V) (m : ℕ), Fintype.card V = 2 * m + 1 → ∀ (i : V), 2 * (Lex.Majority.winChance i (m + 1) - 1 / 2) = Lex.Elections.psi m

def E02_107_c7 : Prop :=
  ∀ (c : ℝ) (hc : 0 < c), (Lex.Elections.council19 c hc).power 0 = (Lex.Elections.council19 c hc).power 1 ∧ (Lex.Elections.council19 c hc).beta 1 / (Lex.Elections.council19 c hc).beta 0 = 128 / 35

def E02_107_c8 : Prop :=
  Lex.Elections.assembly Lex.Elections.sB {1, 2} = Bool.true ∧ Lex.Elections.assembly Lex.Elections.nB {1, 2} = Bool.false

def E02_107_c9 : Prop :=
  ∀ (μ : Finset (Fin 3) → ℝ), (∀ (S : Finset (Fin 3)), 0 ≤ μ S) → 0 < μ {1, 2} → ∀ (φ : ℝ → ℝ), φ 0 < φ 1 → Lex.Majority.veilValue Lex.Elections.nB μ φ (Lex.Elections.assembly Lex.Elections.sB) < Lex.Majority.veilValue Lex.Elections.nB μ φ (Lex.Elections.assembly Lex.Elections.nB)

def E02_107_c10 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) [inst : DecidableEq ι] (pol : W.Being → ι) (T : ℕ) (φ : ℝ → ℝ)
    (l : C.Law),
    C.value T φ l = ∑ p ∈ Finset.image pol (W.upto T), ∑ b ∈ W.upto T with pol b = p, C.chance b * C.expect φ l b

def E02_107_c11 : Prop :=
  ∀ (ι : Type) [inst : Fintype ι] [inst_1 : DecidableEq ι] (v : ι → Bool),
    2 ≤ Finset.card {i : ι | v i = Bool.false} →
      Lex.VotingMath.BeingsPass v →
        Lex.VotingMath.politiesFor (Lex.VotingMath.yesBloc v) v <
            Lex.VotingMath.politiesAgainst (Lex.VotingMath.yesBloc v) v ∧
          Lex.VotingMath.PolityPasses Lex.VotingMath.singletons v ∧
            Lex.VotingMath.Splits Lex.VotingMath.singletons (Lex.VotingMath.yesBloc v) ∧ Lex.VotingMath.BeingsPass v

def E02_107 : Prop :=
  E02_107_c1 ∧ E02_107_c2 ∧ E02_107_c3 ∧ E02_107_c4 ∧ E02_107_c5 ∧ E02_107_c6 ∧ E02_107_c7 ∧ E02_107_c8 ∧ E02_107_c9 ∧ E02_107_c10 ∧ E02_107_c11

theorem E02_107_holds : E02_107 := by
  unfold E02_107
  exact ⟨(by unfold E02_107_c1; exact @Lex.Elections.Council.equal_votes_favour_small), (by unfold E02_107_c2; exact @Lex.Elections.Council.proportional_favours_large), (by unfold E02_107_c3; exact @Lex.Elections.Council.equal_power_iff), (by unfold E02_107_c4; exact @Lex.Elections.Council.penrose_sq_bounds), (by unfold E02_107_c5; exact @Lex.Elections.psi_sqrt_tendsto), (by unfold E02_107_c6; exact @Lex.Elections.decisive_eq), (by unfold E02_107_c7; exact @Lex.Elections.penrose_example), (by unfold E02_107_c8; exact @Lex.Elections.bloc_flips), (by unfold E02_107_c9; exact @Lex.Elections.bloc_sqrt_worse), (by unfold E02_107_c10; exact @Lex.International.value_by_polity), (by unfold E02_107_c11; exact @Lex.VotingMath.polity_split_flips)⟩

def E02_108_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (li lu : C.Law), li ∈ C.feasible → lu ∈ C.feasible → (∀ (s : C.State) (b : W.Being), C.welfare li s b = C.welfare lu s b) → (C.Justified li ↔ C.Justified lu)

def E02_108_c2 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Space.Models.wInd fun x x_1 => 2).Superior Bool.true Bool.false ∧ ¬(Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Space.Models.wInd fun x x_1 => 2).Justified Bool.false ∧ Lex.BadMinority (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Space.Models.wInd fun x x_1 => 2)

def E02_108_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (li lu : C.Law), li ∈ C.feasible → (∀ (s : C.State) (b : W.Being), C.welfare lu s b ≤ C.welfare li s b) → ∀ (s₀ : C.State) (b₀ : W.Being), C.welfare lu s₀ b₀ < C.welfare li s₀ b₀ → ¬C.Justified lu

def E02_108_c4 : Prop :=
  Lex.Subsidiarity.Reassign Lex.Subsidiarity.Models.colony Lex.Subsidiarity.Models.mv Lex.Subsidiarity.Models.colonyCan ∧ Lex.Subsidiarity.AbleReading Lex.Subsidiarity.Models.colony Lex.Subsidiarity.Models.mv Lex.Subsidiarity.Models.colonyCan ∧ Lex.Subsidiarity.Devolution Lex.Subsidiarity.Models.colony Lex.Subsidiarity.Models.mv Lex.Subsidiarity.Models.colonyCan ∧ Lex.Subsidiarity.Unable Lex.Subsidiarity.Models.colony ∧ Lex.Subsidiarity.Delay Lex.Subsidiarity.Models.colony Lex.Subsidiarity.Models.colonyCan Lex.Subsidiarity.Models.seatOf (fun x => Lex.Place.colony 0) (fun x => 60) Lex.Subsidiarity.Models.distOf ∧ Lex.Subsidiarity.Models.colony.Justified 0 ∧ ∀ (l : Lex.Subsidiarity.Models.colony.Law), Lex.Subsidiarity.Models.colony.Justified l → Lex.Subsidiarity.Models.seatOf (Lex.Subsidiarity.Models.colony.assigned l ()) = Lex.Place.colony 0

def E02_108 : Prop :=
  E02_108_c1 ∧ E02_108_c2 ∧ E02_108_c3 ∧ E02_108_c4

theorem E02_108_holds : E02_108 := by
  unfold E02_108
  exact ⟨(by unfold E02_108_c1; exact @Lex.Space.independence_iff), (by unfold E02_108_c2; exact @Lex.Space.Models.independence_needs_treaty), (by unfold E02_108_c3; exact @Lex.Space.union_not_justified), (by unfold E02_108_c4; exact @Lex.Subsidiarity.Models.colony_result)⟩

def E02_109_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Lex.Cyberspace.Geography W) (pol : G.Site → G.Polity), G.Partition pol → ∀ (k t : W.Being) (x : G.Site), G.hw k = {x} → ∀ (lU lH : C.Law) (jU : G.Polity), jU ≠ pol x → C.HarmInBadHands lU lH k t → lH ∈ C.feasible → ¬C.Justified lU

def E02_109_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Lex.Cyberspace.Geography W) (pol : G.Site → G.Polity), G.Partition pol → ∀ (k t : W.Being) (lU lH : C.Law) (jU : G.Polity), (∀ y ∈ G.hw k, pol y ≠ jU) → ∀ (x : G.Site), x ∈ G.hw k → C.HarmInBadHands lU lH k t → lH ∈ C.feasible → ¬C.Justified lU

def E02_109_c3 : Prop :=
  ∀ (W : Lex.World) (G : Lex.Cyberspace.Geography W) (pol : G.Site → G.Polity), G.Partition pol → ∀ (k : W.Being) (j : G.Polity), (∀ x ∈ G.hw k, pol x ≠ j) → ¬G.Enforceable j k

def E02_109_c4 : Prop :=
  ∀ (f₁ f₂ : ℝ), 0 < f₁ → 0 < f₂ → ∀ (a : Fin 3), 0 < Min.min f₁ f₂ ∧ Min.min f₁ f₂ ≤ Lex.Cyberspace.conflictSanction f₁ f₂ a

def E02_109_c5 : Prop :=
  ∀ (f₁ f₂ : ℝ), Lex.Cyberspace.conflictSanction f₁ f₂ 1 - Lex.Cyberspace.conflictSanction f₁ f₂ 0 = f₁ - f₂ ∧ Lex.Cyberspace.singleSanction f₁ 1 - Lex.Cyberspace.singleSanction f₁ 0 = f₁

def E02_109_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Lex.Cyberspace.Geography W) (lvl : G.Polity → C.Level), Lex.Cyberspace.Reach C G lvl → ∀ (pol : G.Site → G.Polity), G.Partition pol → ∀ (b : W.Being), (G.hw b).Nonempty → ∃ j, b ∈ C.scope (lvl j)

def E02_109_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Lex.Cyberspace.Geography W) (pol : G.Site → G.Polity), G.Partition pol → ∀ (k t : W.Being) (x : G.Site), G.hw k = {x} → ∀ (lU lH : C.Law) (jU : G.Polity), jU ≠ pol x → C.HarmInBadHands lU lH k t → lH ∈ C.feasible → ¬C.Justified lU

def E02_109 : Prop :=
  E02_109_c1 ∧ E02_109_c2 ∧ E02_109_c3 ∧ E02_109_c4 ∧ E02_109_c5 ∧ E02_109_c6 ∧ E02_109_c7

theorem E02_109_holds : E02_109 := by
  unfold E02_109
  exact ⟨(by unfold E02_109_c1; exact @Lex.Cyberspace.hardware_rule), (by unfold E02_109_c2; exact @Lex.Cyberspace.unreached_rule_rejected), (by unfold E02_109_c3; exact @Lex.Cyberspace.Geography.effects_unenforceable), (by unfold E02_109_c4; exact @Lex.Cyberspace.conflict_always_sanctioned), (by unfold E02_109_c5; exact @Lex.Cyberspace.conflict_margin), (by unfold E02_109_c6; exact @Lex.Cyberspace.court_for_every_being), (by unfold E02_109_c7; exact @Lex.Derived.cyberspace_hardware_rule)⟩

def E02_110_c1 : Prop :=
  ∀ (vA vB τA τB e : ℝ), vB - τB - e ≤ vA - τA → vA = vB → τA ≤ τB + e

def E02_110_c2 : Prop :=
  ∀ (β : Type) (Gd : Type) (S : Finset β) (u : β → Gd → ℝ) (choice : β → Gd), (∀ (b : β) (g : Gd), u b g ≤ u b (choice b)) → ∀ (g : Gd), LE.le (α := ℝ) (∑ b ∈ S, u b g) (∑ b ∈ S, u b (choice b))

def E02_110_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (j : C.Level) (M : Set W.Being), C.scope j = M → ∀ (t : C.Task), C.able j t → C.affected t ⊆ M

def E02_110_c4 : Prop :=
  ∀ (W : Lex.World) (G : Lex.Cyberspace.Geography W) (pol : G.Site → G.Polity), G.Partition pol → ∀ (j : G.Polity), (∀ (x : G.Site), pol x ≠ j) → ∀ (b : W.Being), ¬G.Enforceable j b

def E02_110_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : Lex.Liberties C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (l : C.Law) (b : W.Being) (x : W.Liberty), ¬C.free l b x → bySurrender l b x → irreversible l b x → l ∉ C.PaternalismRules L bySurrender irreversible

def E02_110_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (κ : ℝ), 0 ≤ κ → ∀ (ν : W.Being → ℝ), (∀ (b : W.Being), 0 ≤ ν b) → ∀ (y : W.Being), ν y = 0 → (C.ExactRule (Lex.Standing.withEntity C κ ν) ↔ ∀ (b : W.Being), κ * ν b = 0)

def E02_110_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (J Gd : Type) (home : W.Being → J) (best : J → Gd)
    (u : C.State → W.Being → Gd → ℝ) (g : Gd) (lclub lcen : C.Law),
    lclub ∈ C.feasible →
      (∀ (s : C.State) (b : W.Being), C.welfare lclub s b = u s b (best (home b))) →
        (∀ (s : C.State) (b : W.Being), C.welfare lcen s b = u s b g) →
          (∀ (s : C.State) (b : W.Being) (g' : Gd), g' ≠ best (home b) → u s b g' < u s b (best (home b))) →
            ∀ (b₁ b₂ : W.Being), best (home b₁) ≠ best (home b₂) → ∀ (s₀ : C.State), ¬C.Justified lcen

def E02_110_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (J G : Type) (home : W.Being → J) (best : J → G)
    (u : C.State → W.Being → G → ℝ) (g : G) (lloc lcen : C.Law),
    lloc ∈ C.feasible →
      (∀ (s : C.State) (b : W.Being), C.welfare lloc s b = u s b (best (home b))) →
        (∀ (s : C.State) (b : W.Being), C.welfare lcen s b = u s b g) →
          (∀ (s : C.State) (b : W.Being) (g' : G), g' ≠ best (home b) → u s b g' < u s b (best (home b))) →
            ∀ (b₁ b₂ : W.Being), best (home b₁) ≠ best (home b₂) → ∀ (s₀ : C.State), ¬C.Justified lcen

def E02_110 : Prop :=
  E02_110_c1 ∧ E02_110_c2 ∧ E02_110_c3 ∧ E02_110_c4 ∧ E02_110_c5 ∧ E02_110_c6 ∧ E02_110_c7 ∧ E02_110_c8

theorem E02_110_holds : E02_110 := by
  unfold E02_110
  exact ⟨(by unfold E02_110_c1; exact @Lex.Cyberspace.club_fee_bound), (by unfold E02_110_c2; exact @Lex.Cyberspace.tiebout_sum), (by unfold E02_110_c3; exact @Lex.Cyberspace.club_tasks_members), (by unfold E02_110_c4; exact @Lex.Cyberspace.Geography.club_cannot_enforce), (by unfold E02_110_c5; exact @Lex.Cyberspace.club_exit), (by unfold E02_110_c6; exact @Lex.Cyberspace.club_no_own_standing), (by unfold E02_110_c7; exact @Lex.Cyberspace.clubs_beat_uniform), (by unfold E02_110_c8; exact @Lex.Subsidiarity.oates_not_justified)⟩

def E02_111_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (l l' : C.Law) (a c g L κ δ : ℝ), Lex.Representation.TwoGroup C (Lex.Representation.Present W) l l' a c g L → Lex.Representation.EveryLaterHuman W → Lex.Representation.PerGen C κ → 0 ≤ δ → δ < 1 → L * (κ / (1 - δ)) < g * Lex.Representation.wIn C (Lex.Representation.Present W) 0 → (∀ (T : ℕ), 0 < Lex.Representation.discGain C δ l l' T) ∧ C.Superior l' l

def E02_111_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (l l' : C.Law) (a c g L : ℝ), Lex.Representation.TwoGroup C (Lex.Representation.Present W) l l' a c g L → Lex.Representation.EveryLaterHuman W → C.Superior l' l

def E02_111_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (T : ℕ), Lex.Representation.discGain C 1 l l' T = C.netGain l l' T

def E02_111_c4 : Prop :=
  (∀ (T : ℕ), 0 < Lex.Representation.discGain Lex.Representation.Models.contractD (1 / 2) Bool.true Bool.false T) ∧ Lex.Representation.Models.contractD.Superior Bool.false Bool.true

def E02_111_c5 : Prop :=
  ∀ (δ : ℝ), δ < 2 / 3 → δ * (3 / 2) - 1 < 0 ∧ Lex.CostBenefit.Models.discC.Superior Bool.true Bool.false ∧ ¬Lex.CostBenefit.Models.discC.Justified Bool.false ∧ Lex.BadMinority Lex.CostBenefit.Models.discC

open scoped Classical in

def E02_111_c6 : Prop :=
  (∀ (s : Lex.Representation.Models.contractGrowth.State) (b : Lex.Representation.Models.worldB.Being),
      Lex.Representation.Models.contractGrowth.welfare Bool.true s b =
        if Lex.Representation.Voter Lex.Representation.Models.worldB () b then (1 : ℝ) + (1 : ℝ)
        else (3 : ℝ) - (3 / 2 : ℝ)) ∧
    (∀ (s : Lex.Representation.Models.contractGrowth.State) (b : Lex.Representation.Models.worldB.Being),
        Lex.Representation.Models.contractGrowth.welfare Bool.false s b =
          if Lex.Representation.Voter Lex.Representation.Models.worldB () b then (1 : ℝ) else (3 : ℝ)) ∧
      ¬(3 : ℝ) ≤ (1 : ℝ) ∧
        (∀ (T : ℕ),
            (1 : ℕ) ≤ T → Lex.Representation.Models.contractGrowth.netGain Bool.true Bool.false T < (0 : ℝ)) ∧
          Lex.Representation.MajorityFor Lex.Representation.Models.contractGrowth
              {(0 : Lex.Representation.Models.worldB.Being)} Bool.true Bool.false ∧
            Lex.Representation.Models.contractGrowth.Justified Bool.true

def E02_111 : Prop :=
  E02_111_c1 ∧ E02_111_c2 ∧ E02_111_c3 ∧ E02_111_c4 ∧ E02_111_c5 ∧ E02_111_c6

theorem E02_111_holds : E02_111 := by
  unfold E02_111
  exact ⟨(by unfold E02_111_c1; exact @Lex.Representation.discounting_underprovides), (by unfold E02_111_c2; exact @Lex.Representation.permanent_loss_rejected), (by unfold E02_111_c3; exact @Lex.Representation.discGain_one), (by unfold E02_111_c4; exact @Lex.Representation.Models.modelD_discounting), (by unfold E02_111_c5; exact @Lex.CostBenefit.Models.discounting_rejected), (by unfold E02_111_c6; exact @Lex.Representation.Models.growth_needed)⟩

def E02_112_c1 : Prop :=
  Lex.Markets.MarketLaw Lex.Markets.marketC (fun x => Lex.Markets.eUneq) Lex.Markets.idAlloc Lex.Markets.lLF ∧ Lex.Markets.marketC.Efficient Lex.Markets.lLF ∧ ¬Lex.Markets.marketC.Justified Lex.Markets.lLF ∧ Lex.Markets.marketC.Superior Lex.Markets.lStar Lex.Markets.lLF ∧ Lex.Markets.marketC.Justified Lex.Markets.lStar ∧ Lex.Markets.MarketAfterRedistribution Lex.Markets.marketC (fun x => Lex.Markets.eUneq) Lex.Markets.idAlloc Lex.Markets.lStar

def E02_112_c2 : Prop :=
  Lex.Markets.marketC.Superior Lex.Markets.lStar Lex.Markets.lLF

def E02_112_c3 : Prop :=
  ∀ (W : Lex.World) (inst : Fintype W.Being) (G : Type) (inst_1 : Fintype G) (C : Lex.Contract W) (E : C.State → Lex.Markets.Economy W.Being G) (alloc : C.Law → C.State → W.Being → G → ℝ) (_inst : Nonempty W.Being) (l : C.Law), C.Justified l → Lex.Markets.OwnBundle C E alloc → Lex.Markets.Scarce C E alloc → Lex.Markets.Nonsatiated C E → Lex.Markets.Rich C E alloc → (∀ (s : C.State) (b : W.Being), Lex.Markets.ConvexPrefs ((E s).u b)) → (∀ (s : C.State) (b : W.Being), ContinuousOn ((E s).u b) {y | 0 ≤ y}) → (∀ (s : C.State) (b : W.Being) (g : G), 0 < alloc l s b g) → Lex.Markets.MarketAfterRedistribution C E alloc l

def E02_112_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lu le : C.Law), (∀ (s : C.State), ∀ b ∈ G, C.welfare le s b = Lex.MarketFailures.mean C G lu s) → (∀ (s : C.State), ∀ b ∉ G, C.welfare le s b = C.welfare lu s b) → (∃ s, ∃ b ∈ G, C.welfare lu s b ≠ Lex.MarketFailures.mean C G lu s) → C.Superior le lu

def E02_112_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lu le : C.Law), le ∈ C.feasible → (∀ (s : C.State), ∀ b ∈ G, C.welfare le s b = Lex.MarketFailures.mean C G lu s) → (∀ (s : C.State), ∀ b ∉ G, C.welfare le s b = C.welfare lu s b) → (∃ s, ∃ b ∈ G, C.welfare lu s b ≠ Lex.MarketFailures.mean C G lu s) → ¬C.Justified lu

def E02_112_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Gr : Finset W.Being) (lu le : C.Law), (∀ (s : C.State), ∀ b ∈ Gr, C.welfare le s b = Lex.MarketFailures.mean C Gr lu s) → (∀ (s : C.State), ∀ b ∉ Gr, C.welfare le s b = C.welfare lu s b) → (∃ s, ∃ b ∈ Gr, C.welfare lu s b ≠ Lex.MarketFailures.mean C Gr lu s) → C.Superior le lu

def E02_112_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lR lP : C.Law) (v : ℝ), C.Pool G lR lP v → ∀ (s₀ : C.State) (b₀ : W.Being), b₀ ∈ G → C.welfare lR s₀ b₀ < v → C.Superior lP lR

def E02_112_c8 : Prop :=
  ¬(Lex.MarketFailures.Models.extC3 Lex.MarketFailures.Models.FA 0 (-2)).Justified Lex.MarketFailures.Models.lfA

def E02_112 : Prop :=
  E02_112_c1 ∧ E02_112_c2 ∧ E02_112_c3 ∧ E02_112_c4 ∧ E02_112_c5 ∧ E02_112_c6 ∧ E02_112_c7 ∧ E02_112_c8

theorem E02_112_holds : E02_112 := by
  unfold E02_112
  exact ⟨(by unfold E02_112_c1; exact @Lex.Markets.laissezFaire_rejected), (by unfold E02_112_c2; exact @Lex.Markets.lStar_superior_lLF), (by unfold E02_112_c3; exact @Lex.Markets.Justified.marketAfterRedistribution), (by unfold E02_112_c4; exact @Lex.MarketFailures.equalize_superior), (by unfold E02_112_c5; exact @Lex.MarketFailures.unequal_not_justified), (by unfold E02_112_c6; exact @Lex.Derived.prebirth_insurance), (by unfold E02_112_c7; exact @Lex.Contract.Pool.superior), (by unfold E02_112_c8; exact @Lex.MarketFailures.Models.modelA3_laissezFaire_not_justified)⟩

def E02_113_c1 : Prop :=
  ∀ (g t e : ℝ), Lex.BasicIncome.ubiNet g t e = Lex.BasicIncome.nitNet g t e

def E02_113_c2 : Prop :=
  ∀ (ι : Type) (inst : Fintype ι) (g t ω κ σ : ℝ) (e : ι → ℝ) (claim : ι → Prop) (inst_1 : DecidablePred claim) (_inst : Nonempty ι), HSub.hSub (α := ℝ) (∑ i : ι, Lex.BasicIncome.uWel g t ω e i) (∑ i : ι, Lex.BasicIncome.mWel g t κ σ e claim i) = (κ + σ) * Lex.BasicIncome.nClaims claim - ω * Lex.BasicIncome.churn g t e

def E02_113_c3 : Prop :=
  ∀ (ι : Type) (inst : Fintype ι) (g t ω κ σ : ℝ) (e : ι → ℝ) (claim : ι → Prop) (inst_1 : DecidablePred claim) (i : ι), ¬claim i → Lex.BasicIncome.uWel g t ω e i - Lex.BasicIncome.mWel g t κ σ e claim i = Lex.BasicIncome.benefit g t (e i) + (κ * Lex.BasicIncome.nClaims claim - Lex.BasicIncome.unclaimed g t e claim - ω * Lex.BasicIncome.churn g t e) / ↑(Fintype.card ι)

def E02_113_c4 : Prop :=
  ∀ (ι : Type) (inst : Fintype ι) (g t ω κ σ : ℝ) (e : ι → ℝ) (claim : ι → Prop) (inst_1 : DecidablePred claim) (_inst : Nonempty ι), 0 ≤ σ → ω * Lex.BasicIncome.churn g t e + Lex.BasicIncome.unclaimed g t e claim ≤ κ * Lex.BasicIncome.nClaims claim → ∀ (i : ι), Lex.BasicIncome.mWel g t κ σ e claim i ≤ Lex.BasicIncome.uWel g t ω e i

def E02_113_c5 : Prop :=
  ∀ (X w q : ℝ), 0 < q → 0 < w → (w ≤ q → ∀ (p : (Lex.BasicIncome.autoC X w q).Law), (Lex.BasicIncome.autoC X w q).Justified p ↔ p = w) ∧ (q < w → w < 2 * q → ∀ (p : (Lex.BasicIncome.autoC X w q).Law), (Lex.BasicIncome.autoC X w q).Justified p ↔ p = w - q ∨ p = w) ∧ (2 * q ≤ w → ∀ (p : (Lex.BasicIncome.autoC X w q).Law), (Lex.BasicIncome.autoC X w q).Justified p ↔ p = w - q)

def E02_113_c6 : Prop :=
  ∀ (X w q p : ℝ), 0 < q → 0 < w → p < 0 → ¬(Lex.BasicIncome.autoC X w q).Justified p

def E02_113_c7 : Prop :=
  ∀ (X w q p : ℝ), 0 < q → 0 < w → w ≤ q → p ≤ w - q → ¬(Lex.BasicIncome.autoC X w q).Justified p

def E02_113_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (N R : Finset W.Being) (lU lT : C.Law) (v c : ℝ), (∀ (s : C.State), ∀ b ∈ N, C.welfare lT s b = C.welfare lU s b + (v - c)) → (∀ (s : C.State), ∀ b ∈ R, b ∉ N → C.welfare lT s b = C.welfare lU s b - c) → (∀ (s : C.State), ∀ b ∉ N, b ∉ R → C.welfare lT s b = C.welfare lU s b) → v < c → 0 ≤ c → ∀ (b₀ : W.Being), b₀ ∈ N → ∀ (s₀ : C.State), lU ∈ C.feasible → ¬C.Justified lT

def E02_113_c9 : Prop :=
  ∀ (e f ρ : ℝ), 0 ≤ f → ρ * e ≤ f → e + Max.max (f - ρ * e) 0 - (0 + Max.max (f - ρ * 0) 0) = (1 - ρ) * e

def E02_113 : Prop :=
  E02_113_c1 ∧ E02_113_c2 ∧ E02_113_c3 ∧ E02_113_c4 ∧ E02_113_c5 ∧ E02_113_c6 ∧ E02_113_c7 ∧ E02_113_c8 ∧ E02_113_c9

theorem E02_113_holds : E02_113 := by
  unfold E02_113
  exact ⟨(by unfold E02_113_c1; exact @Lex.BasicIncome.ubi_eq_nit), (by unfold E02_113_c2; exact @Lex.BasicIncome.admin_util), (by unfold E02_113_c3; exact @Lex.BasicIncome.admin_nonclaimant), (by unfold E02_113_c4; exact @Lex.BasicIncome.admin_pareto), (by unfold E02_113_c5; exact @Lex.BasicIncome.automation_verdict), (by unfold E02_113_c6; exact @Lex.BasicIncome.credit_not_justified), (by unfold E02_113_c7; exact @Lex.BasicIncome.induced_work_not_justified), (by unfold E02_113_c8; exact @Lex.BasicIncome.workTest_not_justified), (by unfold E02_113_c9; exact @Lex.SocialInsurance.nit_gain)⟩

def E02_114_c1 : Prop :=
  ∀ (e f k : ℝ), e ≤ f → 0 < k → Max.max e f - k < Max.max 0 f

def E02_114_c2 : Prop :=
  ∀ (e f ρ : ℝ), 0 ≤ f → ρ * e ≤ f → e + Max.max (f - ρ * e) 0 - (0 + Max.max (f - ρ * 0) 0) = (1 - ρ) * e

def E02_114_c3 : Prop :=
  ∀ (e f ρ k : ℝ), 0 ≤ f → ρ * e ≤ f → (0 + Max.max (f - ρ * 0) 0 < e + Max.max (f - ρ * e) 0 - k ↔ k < (1 - ρ) * e)

def E02_114_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (vL vH : ℝ → ℝ) (E : ℝ) (alloc : C.Law → Lex.Tax.Alloc) (_inst : Nonempty C.State) (yLs yHs : ℝ), Lex.Tax.TwoTypes C G ty vL vH E alloc → Lex.Tax.Screening vL vH yLs yHs → ∀ (l : C.Law), C.Justified l → Lex.Tax.Admissible vL vH (C.wt G ty Bool.false) (C.wt G ty Bool.true) E (alloc l) → (alloc l).yL ≤ yLs ∧ ∀ (y' : ℝ), 0 ≤ y' → y' ≤ yHs → Lex.Tax.D vL vH (alloc l).yL ≤ Lex.Tax.D vL vH y' → C.wt G ty Bool.false * (y' - vL y') - C.wt G ty Bool.true * Lex.Tax.D vL vH y' ≤ C.wt G ty Bool.false * ((alloc l).yL - vL (alloc l).yL) - C.wt G ty Bool.true * Lex.Tax.D vL vH (alloc l).yL

def E02_114 : Prop :=
  E02_114_c1 ∧ E02_114_c2 ∧ E02_114_c3 ∧ E02_114_c4

theorem E02_114_holds : E02_114 := by
  unfold E02_114
  exact ⟨(by unfold E02_114_c1; exact @Lex.SocialInsurance.topUp_trap), (by unfold E02_114_c2; exact @Lex.SocialInsurance.nit_gain), (by unfold E02_114_c3; exact @Lex.SocialInsurance.nit_works_iff), (by unfold E02_114_c4; exact @Lex.Tax.Justified.bottom_band)⟩

def E02_115_c1 : Prop :=
  ∀ (ι : Type) (Y : Finset ι) (w g : ι → ℝ) (h : ℝ → ℝ) (m : ℝ), ConvexOn ℝ Set.univ h → (∀ t ∈ Y, 0 ≤ w t) → ∑ t ∈ Y, w t = 1 → ∑ t ∈ Y, w t * g t = m → h m ≤ ∑ t ∈ Y, w t * h (g t)

def E02_115_c2 : Prop :=
  ∀ (ι : Type) (Y : Finset ι) (w g : ι → ℝ) (m : ℝ), ∑ t ∈ Y, w t = 1 → ∑ t ∈ Y, w t * g t = m → ∑ t ∈ Y, w t * (g t - m) = 0

def E02_115_c3 : Prop :=
  ∀ (ι : Type) (Y : Finset ι) (w g : ι → ℝ) (m : ℝ) (a : ℝ), ∑ t ∈ Y, w t = 1 → ∑ t ∈ Y, w t * g t = m → ∑ t ∈ Y, w t * (a * g t ^ 2 / 2) - a * m ^ 2 / 2 = a / 2 * ∑ t ∈ Y, w t * (g t - m) ^ 2

def E02_115_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lB lS : C.Law) (ι : Type) (Y : Finset ι) (w g : ι → ℝ) (m : ℝ) (h : ℝ → ℝ) (κ base : W.Being → ℝ), Lex.PublicDebt.Smoothing C G lB lS Y w g m h κ base → ConvexOn ℝ Set.univ h → (∀ t ∈ Y, 0 ≤ w t) → ∑ t ∈ Y, w t = 1 → ∑ t ∈ Y, w t * g t = m → C.Prefers lS lB

def E02_115_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lB lS : C.Law) (ι : Type) (Y : Finset ι)
    (w g : ι → ℝ) (m : ℝ) (h : ℝ → ℝ) (κ base : W.Being → ℝ) [Nonempty C.State],
    Lex.PublicDebt.Smoothing C G lB lS Y w g m h κ base →
      ConvexOn ℝ Set.univ h →
        (∀ t ∈ Y, 0 ≤ w t) →
          ∑ t ∈ Y, w t = 1 →
            ∑ t ∈ Y, w t * g t = m →
              h m < ∑ t ∈ Y, w t * h (g t) →
                (∃ b ∈ G, 0 < κ b) → lS ∈ C.feasible → C.Superior lS lB ∧ ¬C.Justified lB

def E02_115 : Prop :=
  E02_115_c1 ∧ E02_115_c2 ∧ E02_115_c3 ∧ E02_115_c4 ∧ E02_115_c5

theorem E02_115_holds : E02_115 := by
  unfold E02_115
  exact ⟨(by unfold E02_115_c1; exact @Lex.PublicDebt.smoothing_le), (by unfold E02_115_c2; exact @Lex.PublicDebt.cycle_balances), (by unfold E02_115_c3; exact @Lex.PublicDebt.smoothing_gain_quadratic), (by unfold E02_115_c4; exact @Lex.PublicDebt.Smoothing.prefers), (by unfold E02_115_c5; exact @Lex.PublicDebt.Smoothing.superior)⟩

def E02_116_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (F : Finset W.Being) (l0 lI : C.Law) (ρ c : ℝ), Lex.PublicDebt.Invest C F l0 lI ρ c → c ≤ ρ → C.Prefers lI l0 ∧ ¬C.Superior l0 lI

def E02_116_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (F : Finset W.Being) (l0 lI : C.Law) (ρ c : ℝ) (_inst : Nonempty C.State), Lex.PublicDebt.Invest C F l0 lI ρ c → c < ρ → F.Nonempty → lI ∈ C.feasible → C.Superior lI l0 ∧ ¬C.Justified l0

def E02_116_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lB lS : C.Law) (ι : Type) (Y : Finset ι)
    (w g : ι → ℝ) (m : ℝ) (h : ℝ → ℝ) (κ base : W.Being → ℝ) [Nonempty C.State],
    Lex.PublicDebt.Smoothing C G lB lS Y w g m h κ base →
      ConvexOn ℝ Set.univ h →
        (∀ t ∈ Y, 0 ≤ w t) →
          ∑ t ∈ Y, w t = 1 →
            ∑ t ∈ Y, w t * g t = m →
              h m < ∑ t ∈ Y, w t * h (g t) →
                (∃ b ∈ G, 0 < κ b) → lS ∈ C.feasible → C.Superior lS lB ∧ ¬C.Justified lB

def E02_116_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (P F : Finset W.Being) (g c : ℝ) (_inst : Nonempty C.State) (lE lX : C.Law), C.Shift P F lE lX g c → lE ∈ C.feasible → ∀ (m : ℝ), (∀ (s : C.State), ∀ b ∈ P, m ≤ C.welfare lE s b) → (∀ (s : C.State), ∀ b ∈ F, C.welfare lE s b ≤ m) → Lex.PublicDebt.Repays C P F g c → 0 < c → F.Nonempty → C.Superior lE lX ∧ ¬C.Justified lX

def E02_116 : Prop :=
  E02_116_c1 ∧ E02_116_c2 ∧ E02_116_c3 ∧ E02_116_c4

theorem E02_116_holds : E02_116 := by
  unfold E02_116
  exact ⟨(by unfold E02_116_c1; exact @Lex.PublicDebt.golden_rule), (by unfold E02_116_c2; exact @Lex.PublicDebt.golden_rule_superior), (by unfold E02_116_c3; exact @Lex.PublicDebt.Smoothing.superior), (by unfold E02_116_c4; exact @Lex.PublicDebt.overshoot_not_justified)⟩

def E02_117_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Q : Lex.WeightedSupermajority.WVote C), Q.F₂ = 0 → 0 ≤ Q.a → 0 < Q.b → Q.b ≤ Q.F₁ → Q.b * Q.tot < Q.m * Q.F₁ → ∀ (θ₀ : ℝ), (∀ (s : C.State), ¬Q.pass θ₀ s) → Q.law θ₀ ∈ C.feasible → ∀ (θ : ℝ), C.Justified (Q.law θ) → ∀ (s : C.State), ¬Q.pass θ s

def E02_117_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Q : Lex.WeightedSupermajority.WVote C), Q.F₂ = 0 → 0 ≤ Q.a → 0 < Q.b → Q.b ≤ Q.F₁ → Q.b * Q.tot < Q.m * Q.F₁ → ∀ (θ₀ : ℝ), (∀ (s : C.State), ¬Q.pass θ₀ s) → Q.law θ₀ ∈ C.feasible → ∀ (θ : ℝ), C.Justified (Q.law θ) → ∀ (s : C.State), ¬Q.pass θ s

def E02_117_c3 : Prop :=
  ∀ (ι : Type) (V : Finset ι) (vote : ι → Prop) (inst : DecidablePred vote), (∀ v ∈ V, vote v) → ∀ (q : ℕ), q ≤ (Finset.filter vote V).card ↔ q ≤ V.card

def E02_117_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (v : W.Being) (yes no : C.Action) (g : ℝ),
    W.actor v → C.selfish s v → C.payoffIf l s v yes = C.payoffIf l s v no + g → 0 < g → C.act l s v ≠ no

def E02_117 : Prop :=
  E02_117_c1 ∧ E02_117_c2 ∧ E02_117_c3 ∧ E02_117_c4

theorem E02_117_holds : E02_117 := by
  unfold E02_117
  exact ⟨(by unfold E02_117_c1; exact @Lex.PublicDebt.brake_unamendable), (by unfold E02_117_c2; exact @Lex.WeightedSupermajority.WVote.unamendable), (by unfold E02_117_c3; exact @Lex.PublicDebt.all_for_passes), (by unfold E02_117_c4; exact @Lex.PublicDebt.selfish_votes_for_debt)⟩

def E02_118_c1 : Prop :=
  ∀ (v p L r y : ℝ), Lex.Transitions.surplus v p L r y ≤ Lex.Transitions.surplus v p L 0 y

def E02_118_c2 : Prop :=
  ∀ (v p L r y : ℝ), Lex.Transitions.socX v p L < y → y ≤ Lex.Transitions.privX v p L r → Lex.Transitions.surplus v p L r y < Lex.Transitions.surplus v p L 0 y

def E02_118_c3 : Prop :=
  ∀ (v p L r : ℝ), 0 < p → 0 < L → 0 < r → Lex.Transitions.socX v p L < Lex.Transitions.privX v p L r

def E02_118_c4 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (v p L r y t : ℝ), 0 ≤ p → p ≤ 1 → φ (Max.max (Lex.Transitions.privX v p L r) y) + (p * φ (t - Lex.Transitions.paid v p L r y) + (1 - p) * φ t) ≤ φ (Max.max (Lex.Transitions.socX v p L) y + p * Lex.Transitions.paid v p L r y) + φ (t - p * Lex.Transitions.paid v p L r y)

def E02_118_c5 : Prop :=
  ∀ (v p L r y t : ℝ), Lex.Transitions.socX v p L < y → y ≤ Lex.Transitions.privX v p L r → Max.max (Lex.Transitions.privX v p L r) y + (p * (t - Lex.Transitions.paid v p L r y) + (1 - p) * t) < Max.max (Lex.Transitions.socX v p L) y + p * Lex.Transitions.paid v p L r y + (t - p * Lex.Transitions.paid v p L r y)

def E02_118_c6 : Prop :=
  ∀ (v p L r y t : ℝ), Max.max (Lex.Transitions.privX v p L r) y + (t - p * Lex.Transitions.paid v p L r y) ≤ Max.max (Lex.Transitions.socX v p L) y + t

def E02_118_c7 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Transitions.Models.wK fun x x_1 => 2).Superior Bool.true Bool.false ∧ ¬(Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Transitions.Models.wK fun x x_1 => 2).Justified Bool.false ∧ (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Transitions.Models.wK fun x x_1 => 2).Justified Bool.true ∧ Lex.BadMinority (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.Transitions.Models.wK fun x x_1 => 2)

def E02_118 : Prop :=
  E02_118_c1 ∧ E02_118_c2 ∧ E02_118_c3 ∧ E02_118_c4 ∧ E02_118_c5 ∧ E02_118_c6 ∧ E02_118_c7

theorem E02_118_holds : E02_118 := by
  unfold E02_118
  exact ⟨(by unfold E02_118_c1; exact @Lex.Transitions.surplus_le), (by unfold E02_118_c2; exact @Lex.Transitions.relief_overinvests), (by unfold E02_118_c3; exact @Lex.Transitions.band_nonempty), (by unfold E02_118_c4; exact @Lex.Transitions.kaplow_role_lottery), (by unfold E02_118_c5; exact @Lex.Transitions.kaplow_strict), (by unfold E02_118_c6; exact @Lex.Transitions.kaplow_id), (by unfold E02_118_c7; exact @Lex.Transitions.Models.kaplow_consistent)⟩

def E02_119_c1 : Prop :=
  ∀ (P E : Finset ℕ) (h : ℝ) (c : ℕ → ℝ), Lex.Transitions.gfCost P (Lex.Transitions.effSet P h c) h c ≤ Lex.Transitions.gfCost P E h c

def E02_119_c2 : Prop :=
  ∀ (P : Finset ℕ) (h : ℝ) (c : ℕ → ℝ), Antitone c → ∀ (t t' : ℕ), t ∈ Lex.Transitions.effSet P h c → t' ≤ t → t' ∈ P → t' ∈ Lex.Transitions.effSet P h c

def E02_119_c3 : Prop :=
  ∀ (P : Finset ℕ) (h : ℝ) (c : ℕ → ℝ) (t : ℕ), t ∈ P → c t < h → Lex.Transitions.gfCost P (Lex.Transitions.effSet P h c) h c < Lex.Transitions.gfCost P P h c

def E02_119_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → ∀ (lP lE : C.Law), lE ∈ C.feasible → ∀ (κ : C.State → ℝ) (P : Finset ℕ) (h : ℝ) (c : ℕ → ℝ), (∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lE s b) → (∀ (s : C.State), C.total G lP s = κ s - Lex.Transitions.gfCost P P h c) → (∀ (s : C.State), C.total G lE s = κ s - Lex.Transitions.gfCost P (Lex.Transitions.effSet P h c) h c) → (∀ (s : C.State), C.lossOf G lP lE s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (Lex.Transitions.gfCost P P h c - Lex.Transitions.gfCost P (Lex.Transitions.effSet P h c) h c) → ¬C.Justified lP

def E02_119_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (l l' : C.Law) (_inst : Nonempty C.State) (κ : C.State → ℝ) (x y : ℝ), C.BoundedTransfers G → l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s = κ s - x) → (∀ (s : C.State), C.total G l' s = κ s - y) → y < x → ¬C.Justified l

def E02_119 : Prop :=
  E02_119_c1 ∧ E02_119_c2 ∧ E02_119_c3 ∧ E02_119_c4 ∧ E02_119_c5

theorem E02_119_holds : E02_119 := by
  unfold E02_119
  exact ⟨(by unfold E02_119_c1; exact @Lex.Transitions.gfCost_opt), (by unfold E02_119_c2; exact @Lex.Transitions.effSet_initial), (by unfold E02_119_c3; exact @Lex.Transitions.permanent_lt), (by unfold E02_119_c4; exact @Lex.Migrate.TransitionsW.permanent_grandfathering_not_justified_W), (by unfold E02_119_c5; exact @Lex.Contract.costlier_not_justified_bt)⟩

def E02_120_c1 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (n : ℕ) (w g c k : ℝ), 0 ≤ k → c ≤ (↑n + 1) * k → c ≤ g → ↑n * φ (w - k) + φ (w + g - k) ≤ ↑n * φ w + φ (w + g - c)

def E02_120_c2 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (n : ℕ) (w g m kr k' : ℝ), 0 ≤ k' → m ≤ (↑n + 1) * k' → m ≤ g → ↑n * φ (w - (kr + k')) + φ (w + g - (kr + k')) ≤ ↑n * φ (w - kr) + φ (w + g - m - kr)

def E02_120_c3 : Prop :=
  ∀ (n : ℕ) (w g c k : ℝ), ↑n * w + (w + g - c) - (↑n * (w - k) + (w + g - k)) = (↑n + 1) * k - c

def E02_120_c4 : Prop :=
  ∀ (φ : ℝ → ℝ),
    Lex.Chooser φ →
      ∀ (n : ℕ),
        0 < n → ∀ (wL wG x : ℝ), 0 ≤ x → wL + x ≤ wG - x / ↑n → φ wL + ↑n * φ wG ≤ φ (wL + x) + ↑n * φ (wG - x / ↑n)

def E02_120_c5 : Prop :=
  ∃ (C : Lex.Contract (Lex.Worlds.humans 2)) (S : Lex.DueProcess.Sanctions C) (l : C.Law),
    Lex.DueProcess.Announced S ∧ ¬Lex.DueProcess.CostOnly S ∧ C.Justified l ∧ S.Retroactive l

def E02_120 : Prop :=
  E02_120_c1 ∧ E02_120_c2 ∧ E02_120_c3 ∧ E02_120_c4 ∧ E02_120_c5

theorem E02_120_holds : E02_120 := by
  unfold E02_120
  exact ⟨(by unfold E02_120_c1; exact @Lex.Transitions.legacy_liability), (by unfold E02_120_c2; exact @Lex.Transitions.legacy_capped), (by unfold E02_120_c3; exact @Lex.Transitions.legacy_id_gain), (by unfold E02_120_c4; exact @Lex.Contract.share_loss), (by unfold E02_120_c5; exact @Lex.DueProcess.costOnly_needed)⟩

def E02_121_c1 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (q w x : ℝ), 0 ≤ q → q ≤ 1 → q * φ (w - x) + (1 - q) * φ w ≤ φ (w - q * x)

def E02_121_c2 : Prop :=
  ∀ (q w x : ℝ), q * (w - x) + (1 - q) * w = w - q * x

def E02_121_c3 : Prop :=
  ∀ (θ ρ t f : ℝ), 0 < θ → 0 < t → Lex.Transitions.evadeCost 1 θ ρ t f < t

def E02_121 : Prop :=
  E02_121_c1 ∧ E02_121_c2 ∧ E02_121_c3

theorem E02_121_holds : E02_121 := by
  unfold E02_121
  exact ⟨(by unfold E02_121_c1; exact @Lex.Transitions.prospective_beats_retro), (by unfold E02_121_c2; exact @Lex.Transitions.retro_id_eq), (by unfold E02_121_c3; exact @Lex.Transitions.discretion_unravels)⟩

def E02_125_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ) (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ), Lex.Space.Race C G lr base V c win t e → ∀ (la : C.Law), la ∈ C.feasible → (∀ (s : C.State), ∀ b ∈ G, base b < C.welfare la s b) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lr s b ≤ C.welfare la s b) → ¬C.Justified lr

def E02_125_c2 : Prop :=
  ∀ (a g : ℝ → ℝ) (D : Set ℝ), StrictMonoOn g D → ∀ (lam lam' T T' : ℝ), lam < lam' → T ∈ D → T' ∈ D → (∀ S ∈ D, a T + lam * g T ≤ a S + lam * g S) → (∀ S ∈ D, a T' + lam' * g T' ≤ a S + lam' * g S) → T' ≤ T

def E02_125_c3 : Prop :=
  ∀ (q q' R k : ℝ), q' ≤ q → 0 ≤ R → Lex.Rectification.Invests q R k → Lex.Rectification.Invests q' R k

def E02_125_c4 : Prop :=
  ∀ (q R : ℝ), 0 < q → 0 < R → ∃ k ≤ R, ¬Lex.Rectification.Invests q R k

def E02_125 : Prop :=
  E02_125_c1 ∧ E02_125_c2 ∧ E02_125_c3 ∧ E02_125_c4

theorem E02_125_holds : E02_125 := by
  unfold E02_125
  exact ⟨(by unfold E02_125_c1; exact @Lex.PropertyII.firstPossession_not_justified), (by unfold E02_125_c2; exact @Lex.PropertyII.period_anti_proof), (by unfold E02_125_c3; exact @Lex.Rectification.secure_invests_more), (by unfold E02_125_c4; exact @Lex.Rectification.insecure_chills)⟩

def E02_126_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (P : Finset W.Being) (lS lB : C.Law) (c v : C.State → ℝ), Lex.Treaties.Breach C P lS lB c v → P.Nonempty → (∃ s, v s < c s) → lB ∈ C.feasible → ¬C.Justified lS

def E02_126_c2 : Prop :=
  ∀ (p c v : ℝ), Lex.Contracts.sellerPay p c v 0 Bool.true < Lex.Contracts.sellerPay p c v 0 Bool.false ↔ v < c

def E02_126_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (F : Finset W.Being) (lP lW : C.Law) (c v : C.State → ℝ), Lex.Treaties.Breach C F lP lW c v → F.Nonempty → (∃ s, v s < c s) → lW ∈ C.feasible → C.Superior lW lP ∧ ¬C.Justified lP

def E02_126 : Prop :=
  E02_126_c1 ∧ E02_126_c2 ∧ E02_126_c3

theorem E02_126_holds : E02_126 := by
  unfold E02_126
  exact ⟨(by unfold E02_126_c1; exact @Lex.Treaties.Breach.not_justified), (by unfold E02_126_c2; exact @Lex.Treaties.breach_iff), (by unfold E02_126_c3; exact @Lex.Treaties.perpetual_not_justified)⟩

def E02_127_c1 : Prop :=
  ∀ (β V s : ℝ), β < 1 → s < V → Lex.Rectification.consentSurplus β V s < V - s

def E02_127_c2 : Prop :=
  ∀ (β V s : ℝ), 0 ≤ β → 0 ≤ Lex.Rectification.consentSurplus β V s

def E02_127_c3 : Prop :=
  ∀ (a V s : ℝ), a ≤ V → V < s → Lex.Rectification.takingSurplus a V s < 0

def E02_127_c4 : Prop :=
  ∀ (V s : ℝ), Lex.Rectification.takingSurplus s V s = Max.max (V - s) 0 ∧ Lex.Rectification.consentSurplus 1 V s = Max.max (V - s) 0

def E02_127 : Prop :=
  E02_127_c1 ∧ E02_127_c2 ∧ E02_127_c3 ∧ E02_127_c4

theorem E02_127_holds : E02_127 := by
  unfold E02_127
  exact ⟨(by unfold E02_127_c1; exact @Lex.Rectification.veto_holdout_loss), (by unfold E02_127_c2; exact @Lex.Rectification.consent_never_wastes), (by unfold E02_127_c3; exact @Lex.Rectification.taking_overtakes), (by unfold E02_127_c4; exact @Lex.Rectification.taking_exact_efficient)⟩

def E02_128_c1 : Prop :=
  ∀ (e₀ β : ℝ), Lex.EducationII.causeErr e₀ β 1 = e₀ + β * (1 - e₀)

def E02_128_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ β : ℝ), 0 ≤ β → e₀ ≤ 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧ Lex.Courts.mass C R.wrong' b = e₀ * case b) → R.burden < β * (1 - e₀) * R.stake case → l' ∈ C.feasible → ¬C.Justified l

def E02_128_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ β : ℝ), 0 ≤ β → e₀ ≤ 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧ Lex.Courts.mass C R.wrong' b = e₀ * case b) → R.burden < β * (1 - e₀) * R.stake case → C.Superior l' l

def E02_128_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ β ε : ℝ), 0 ≤ β → e₀ ≤ 1 → ε ≤ 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.EducationII.causeErr e₀ β 1 * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.EducationII.causeErr e₀ β ε * case b) → R.burden < (1 - ε) * β * (1 - e₀) * R.stake case → C.Superior l' l

def E02_128_c5 : Prop :=
  ∀ (e₀ β ε : ℝ), Lex.EducationII.causeErr e₀ β 1 - Lex.EducationII.causeErr e₀ β ε = (1 - ε) * β * (1 - e₀)

def E02_128 : Prop :=
  E02_128_c1 ∧ E02_128_c2 ∧ E02_128_c3 ∧ E02_128_c4 ∧ E02_128_c5

theorem E02_128_holds : E02_128 := by
  unfold E02_128
  exact ⟨(by unfold E02_128_c1; exact @Lex.EducationII.causeErr_self), (by unfold E02_128_c2; exact @Lex.EducationII.dependent_not_justified), (by unfold E02_128_c3; exact @Lex.EducationII.academicFreedom_superior), (by unfold E02_128_c4; exact @Lex.EducationII.independent_cause_superior), (by unfold E02_128_c5; exact @Lex.EducationII.cause_gap)⟩

def E02_129_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (l l' : C.Law) (k t : W.Being), l' ∈ C.feasible → Lex.Speech.InterestedCensor C l l' k t → D.Only l l' t → ¬C.Justified l

def E02_129 : Prop :=
  E02_129_c1

theorem E02_129_holds : E02_129 := by
  unfold E02_129
  exact (by unfold E02_129_c1; exact @Lex.EducationII.viewpoint_not_justified)

def E02_130_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (l l' : C.Law) (k t : W.Being), l' ∈ C.feasible → Lex.Speech.InterestedCensor C l l' k t → D.Only l l' t → ¬C.Justified l

def E02_130_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (l l' : C.Law) (k t : W.Being), Lex.Speech.InterestedCensor C l l' k t → D.Only l l' t → C.Superior l' l

def E02_130_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty) (k : W.Being) (err : C.State → Prop) (v : ℝ) (D : Lex.Disapproval C), ¬C.free l b x → lift l b x ∈ C.feasible → Lex.Speech.HolderCost C l (lift l b x) b k err v → 0 < v → D.Only l (lift l b x) b → ¬C.WeighedFreedom compt lift l

def E02_130_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty) (k : W.Being) (err : C.State → Prop) (v : ℝ) (D : Lex.Disapproval C), ¬C.free l b x → lift l b x ∈ C.feasible → Lex.Speech.HolderCost C l (lift l b x) b k err v → 0 < v → D.Only l (lift l b x) b → ¬C.WeighedFreedomStrict compt lift l

def E02_130_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (l l' : C.Law) (t : W.Being), D.Only l l' t → Lex.Speech.DirectHarmOnly C l l' t ∅

def E02_130 : Prop :=
  E02_130_c1 ∧ E02_130_c2 ∧ E02_130_c3 ∧ E02_130_c4 ∧ E02_130_c5

theorem E02_130_holds : E02_130 := by
  unfold E02_130
  exact ⟨(by unfold E02_130_c1; exact @Lex.EducationII.viewpoint_not_justified), (by unfold E02_130_c2; exact @Lex.EducationII.viewpoint_superior), (by unfold E02_130_c3; exact @Lex.EducationII.viewpoint_not_weighed), (by unfold E02_130_c4; exact @Lex.EducationII.viewpoint_not_weighedStrict), (by unfold E02_130_c5; exact @Lex.Speech.directHarmOnly_of_only)⟩

def E02_131_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (l l' : C.Law) (k t : W.Being), l' ∈ C.feasible → Lex.Speech.InterestedCensor C l l' k t → D.Only l l' t → ¬C.Justified l

def E02_131_c2 : Prop :=
  (Lex.Speech.Models.regimeM {Lex.Speech.Models.Regime.free, Lex.Speech.Models.Regime.censor} 0 2).Justified Lex.Speech.Models.Regime.censor ∧ ¬(Lex.Speech.Models.regimeM {Lex.Speech.Models.Regime.free, Lex.Speech.Models.Regime.censor} 0 2).free Lex.Speech.Models.Regime.censor 0 () ∧ Lex.Speech.InterestedCensor (Lex.Speech.Models.regimeM {Lex.Speech.Models.Regime.free, Lex.Speech.Models.Regime.censor} 0 2) Lex.Speech.Models.Regime.censor Lex.Speech.Models.Regime.free 1 0

def E02_131 : Prop :=
  E02_131_c1 ∧ E02_131_c2

theorem E02_131_holds : E02_131 := by
  unfold E02_131
  exact ⟨(by unfold E02_131_c1; exact @Lex.EducationII.viewpoint_not_justified), (by unfold E02_131_c2; exact @Lex.Speech.Models.direct_harm_needed)⟩

end Lex.Clauses.Qual.Annex
