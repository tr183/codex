import Lex.Adjudication
import Lex.Administration
import Lex.AppealsOscillating
import Lex.Checks
import Lex.Clauses.Qual.FeaturesAnnex
import Lex.Contracts
import Lex.CounterCourts
import Lex.Courts
import Lex.CourtsChain
import Lex.CriminalGeneral
import Lex.CriminalProcedure
import Lex.Defences
import Lex.Derived
import Lex.DueProcess
import Lex.Evidence
import Lex.FederalCourts
import Lex.FourLimits
import Lex.HumanRights
import Lex.Litigation
import Lex.Migrate.LitigationW
import Lex.MinChoices
import Lex.NationalSecurity
import Lex.Policing
import Lex.Profession
import Lex.Regulation
import Lex.Remedies
import Lex.ResidueRules
import Lex.StatusLifts
import Lex.ThreeActors

set_option linter.unusedVariables false

universe u_1 u_2 u_3 u_4 u_5 u_6

namespace Lex.Clauses.Qual.Annex

def E03_1_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Transfer C l l'), R.Progressive → R.levy ≤ R.relief → 0 < R.relief → C.Superior l' l

def E03_1_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (b₀ : W.Being) (s₀ : C.State) (w L fee : ℝ), (∀ (s : C.State) (b : W.Being), w - L ≤ C.welfare l s b) → C.welfare l' s₀ b₀ = w - L - fee → 0 < fee → ¬C.Superior l' l

def E03_1_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Transfer C l l'),
    R.Progressive → R.levy ≤ R.relief → 0 < R.relief → C.Superior l' l

def E03_1_c4 : Prop :=
  ∀ (τ : ℝ) (hτ0 : 0 < τ),
    τ < 1 / 4 →
      (Lex.ThreeActors.Courts3.CD τ (LT.lt.le hτ0) {0, 2}).Justified 0 ∧
        ∀ (T : ℕ),
          (Lex.ThreeActors.Courts3.CD τ (LT.lt.le hτ0) {0, 2}).value T id 0 <
            (Lex.ThreeActors.Courts3.CD τ (LT.lt.le hτ0) {0, 2}).value T id 2

def E03_1 : Prop :=
  E03_1_c1 ∧ E03_1_c2 ∧ E03_1_c3 ∧ E03_1_c4

theorem E03_1_holds : E03_1 := by
  unfold E03_1
  exact ⟨(by unfold E03_1_c1; exact @Lex.Courts.public_counsel_superior), (by unfold E03_1_c2; exact @Lex.Courts.self_funded_not_superior), (by unfold E03_1_c3; exact @Lex.Courts.Transfer.superior), (by unfold E03_1_c4; exact @Lex.ThreeActors.Courts3.progressive_needed)⟩

def E03_2_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (E : Lex.Courts.ErrorComp C l l'), E.toTransfer.Progressive → E.toTransfer.levy ≤ E.toTransfer.relief → 0 < E.toTransfer.relief → l' ∈ C.feasible → ¬C.Justified l

def E03_2_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (E : Lex.Courts.ErrorComp C l l'), E.toTransfer.Progressive → E.toTransfer.levy ≤ E.toTransfer.relief → 0 < E.toTransfer.relief → C.Superior l' l

def E03_2_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (E : Lex.Courts.ErrorComp C l l'), E.toTransfer.Progressive → (C.Prefers l' l ↔ E.toTransfer.levy ≤ E.toTransfer.relief)

def E03_2_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Transfer C l l'), R.Progressive → R.levy ≤ R.relief → 0 < R.relief → C.Superior l' l

def E03_2_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (E : Lex.Courts.ErrorComp C l l'), E.toTransfer.Progressive → E.toTransfer.levy ≤ E.toTransfer.relief → 0 < E.toTransfer.relief → l' ∈ C.feasible → ¬C.Justified l

def E03_2_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being), W.actor b → C.selfish s b → ∀ (claim stay : C.Action) (a cf : ℝ), C.payoffIf l s b claim = a + 0 - cf → C.payoffIf l s b stay = a → 0 < cf → C.act l s b ≠ claim

def E03_2_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being), W.actor b → C.selfish s b → ∀ (claim stay : C.Action) (a k cf : ℝ), C.payoffIf l s b claim = a + k - cf → C.payoffIf l s b stay = a → cf < k → C.act l s b ≠ stay

def E03_2_c8 : Prop :=
  ∀ (w L k : ℝ), k ≤ L → w - L + k ≤ w

def E03_2_c9 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (χA χV wA wP wV c k h : ℝ), 0 ≤ χA → 0 < χV * (φ wV - φ (wV - h)) → 0 ≤ k → wA - c ≤ wP - k → Lex.Administration.compThr φ χA χV wA wP wV c k h ≤ Lex.DueProcess.measureThr φ χA χV wA wV c h

def E03_2_c10 : Prop :=
  ∀ (χA χV wA wP wV c k h : ℝ), Lex.Administration.compThr id χA χV wA wP wV c k h = Lex.DueProcess.measureThr id χA χV wA wV c h

def E03_2 : Prop :=
  E03_2_c1 ∧ E03_2_c2 ∧ E03_2_c3 ∧ E03_2_c4 ∧ E03_2_c5 ∧ E03_2_c6 ∧ E03_2_c7 ∧ E03_2_c8 ∧ E03_2_c9 ∧ E03_2_c10

theorem E03_2_holds : E03_2 := by
  unfold E03_2
  exact ⟨(by unfold E03_2_c1; exact @Lex.Courts.ErrorComp.uncompensated_not_justified), (by unfold E03_2_c2; exact @Lex.Courts.ErrorComp.superior), (by unfold E03_2_c3; exact @Lex.Courts.ErrorComp.prefers_iff), (by unfold E03_2_c4; exact @Lex.CriminalProcedure.compensation_superior), (by unfold E03_2_c5; exact @Lex.Derived.administration_error_compensation), (by unfold E03_2_c6; exact @Lex.Administration.pay_on_finding_deters), (by unfold E03_2_c7; exact @Lex.Administration.pay_on_claim_invites), (by unfold E03_2_c8; exact @Lex.Administration.bounded_no_gain), (by unfold E03_2_c9; exact @Lex.Administration.compThr_le), (by unfold E03_2_c10; exact @Lex.Administration.compThr_id)⟩

def E03_3_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ β : ℝ), 0 ≤ β → e₀ ≤ 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧ Lex.Courts.mass C R.wrong' b = e₀ * case b) → R.burden < β * (1 - e₀) * R.stake case → C.Superior l' l

def E03_3_c2 : Prop :=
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

def E03_3_c3 : Prop :=
  ∀ (e₀ β d T : ℝ), e₀ + β * (1 - e₀) * (d / T) - e₀ = β * (1 - e₀) * d / T

def E03_3_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ β d T : ℝ), 0 ≤ β → e₀ ≤ 1 → 0 ≤ d → 0 ≤ T → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + β * (1 - e₀) * (d / T)) * case b ∧ Lex.Courts.mass C R.wrong' b = e₀ * case b) → R.burden < β * (1 - e₀) * d / T * R.stake case → C.Superior l' l

def E03_3 : Prop :=
  E03_3_c1 ∧ E03_3_c2 ∧ E03_3_c3 ∧ E03_3_c4

theorem E03_3_holds : E03_3 := by
  unfold E03_3
  exact ⟨(by unfold E03_3_c1; exact @Lex.Adjudication.nonrenewable_superior), (by unfold E03_3_c2; exact @Lex.Courts.insulation_superior), (by unfold E03_3_c3; exact @Lex.Adjudication.postTerm_gap), (by unfold E03_3_c4; exact @Lex.Adjudication.pension_superior)⟩

def E03_4_c1 : Prop :=
  ∀ (e₀ β p : ℝ), e₀ + p * β * (1 - e₀) - (e₀ + p ^ 2 * β * (1 - e₀)) = p * (1 - p) * β * (1 - e₀)

def E03_4_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ β p : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ β → e₀ ≤ 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + p * β * (1 - e₀)) * case b ∧ Lex.Courts.mass C R.wrong' b = (e₀ + p ^ 2 * β * (1 - e₀)) * case b) → R.burden < p * (1 - p) * β * (1 - e₀) * R.stake case → C.Superior l' l

open scoped Classical in

def E03_4_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (K : Lex.Control C),
    Lex.Corporations.ControlTogether C K →
      ∀ (a b : W.Being), K.Same a b → (∑ s ∈ C.states, C.prob s * if C.bad s a ∧ C.bad s b then 1 else 0) = C.pBad a

def E03_4_c4 : Prop :=
  ∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ (N j : ℕ), Lex.Majority.tail p N (j + 1) ≤ Lex.Majority.tail p N j

def E03_4_c5 : Prop :=
  ∀ (p β δ : ℝ) (N j : ℕ), Lex.Majority.tail p N j * β + (1 - Lex.Majority.tail (1 - p) N j) * δ - (Lex.Majority.tail p N (j + 1) * β + (1 - Lex.Majority.tail (1 - p) N (j + 1)) * δ) = Lex.Majority.point p N j * β - Lex.Majority.point (1 - p) N j * δ

def E03_4_c6 : Prop :=
  ∀ (e₀ β κ p δ : ℝ), e₀ + δ + p * β < e₀ + κ * β ↔ δ < (κ - p) * β

def E03_4 : Prop :=
  E03_4_c1 ∧ E03_4_c2 ∧ E03_4_c3 ∧ E03_4_c4 ∧ E03_4_c5 ∧ E03_4_c6

theorem E03_4_holds : E03_4 := by
  unfold E03_4
  exact ⟨(by unfold E03_4_c1; exact @Lex.Adjudication.concurrence_gap), (by unfold E03_4_c2; exact @Lex.Adjudication.concurrence_superior), (by unfold E03_4_c3; exact @Lex.Adjudication.same_control_concur), (by unfold E03_4_c4; exact @Lex.Adjudication.capture_antitone), (by unfold E03_4_c5; exact @Lex.Adjudication.threshold_step), (by unfold E03_4_c6; exact @Lex.Adjudication.lot_better_iff)⟩

def E03_5_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (p e₀ N : ℝ), 0 ≤ p → e₀ ≤ 1 → 1 ≤ N → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (p + (1 - p) * e₀) * case b ∧ Lex.Courts.mass C R.wrong' b = (p / N + (1 - p / N) * e₀) * case b) → R.burden < p * (1 - 1 / N) * (1 - e₀) * R.stake case → C.Superior l' l

def E03_5_c2 : Prop :=
  ∀ (p e₀ N : ℝ), 0 < p → e₀ < 1 → 1 < N → p / N + (1 - p / N) * e₀ < p + (1 - p) * e₀ ∧ e₀ < p / N + (1 - p / N) * e₀

def E03_5_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (y : W.Being) (L : ℝ) (err : C.State → Prop) (inst : DecidablePred err) (lR lL : C.Law), C.WrongedOnly y L err lR lL → 0 < L → (∃ s, err s) → lL ∈ C.feasible → ¬C.Justified lR

def E03_5 : Prop :=
  E03_5_c1 ∧ E03_5_c2 ∧ E03_5_c3

theorem E03_5_holds : E03_5 := by
  unfold E03_5
  exact ⟨(by unfold E03_5_c1; exact @Lex.Courts.random_assignment_superior), (by unfold E03_5_c2; exact @Lex.Courts.assignment_lowers), (by unfold E03_5_c3; exact @Lex.Litigation.repeatPlayer_not_justified)⟩

def E03_6_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ β : ℝ), 0 ≤ β → e₀ ≤ 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧ Lex.Courts.mass C R.wrong' b = e₀ * case b) → R.burden < β * (1 - e₀) * R.stake case → C.Superior l' l

def E03_6_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ β : ℝ), 0 ≤ β → e₀ ≤ 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧ Lex.Courts.mass C R.wrong' b = e₀ * case b) → R.burden < β * (1 - e₀) * R.stake case → l' ∈ C.feasible → ¬C.Justified l

def E03_6_c3 : Prop :=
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

def E03_6 : Prop :=
  E03_6_c1 ∧ E03_6_c2 ∧ E03_6_c3

theorem E03_6_holds : E03_6 := by
  unfold E03_6
  exact ⟨(by unfold E03_6_c1; exact @Lex.NationalSecurity.command_influence_superior), (by unfold E03_6_c2; exact @Lex.NationalSecurity.command_court_not_justified), (by unfold E03_6_c3; exact @Lex.Courts.insulation_superior)⟩

def E03_7_c1 : Prop :=
  ∀ (e₀ β L Kc Km : ℝ), 0 < β → e₀ < 1 → 0 < L → Kc ≤ Km → e₀ * L + Kc < (e₀ + β * (1 - e₀)) * L + Km

def E03_7_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ β : ℝ), 0 ≤ β → e₀ ≤ 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧ Lex.Courts.mass C R.wrong' b = e₀ * case b) → R.burden < β * (1 - e₀) * R.stake case → l' ∈ C.feasible → ¬C.Justified l

def E03_7 : Prop :=
  E03_7_c1 ∧ E03_7_c2

theorem E03_7_holds : E03_7 := by
  unfold E03_7
  exact ⟨(by unfold E03_7_c1; exact @Lex.NationalSecurity.civil_court_at_home), (by unfold E03_7_c2; exact @Lex.NationalSecurity.command_court_not_justified)⟩

def E03_8_c1 : Prop :=
  ∀ (εP εM κ π β : ℝ), εM + κ * π * β < εP + κ * β ↔ εM - εP < κ * (1 - π) * β

def E03_8_c2 : Prop :=
  ∀ (εP εM κ π β : ℝ), κ * (1 - π) * β < εM - εP → εP + κ * β < εM + κ * π * β

def E03_8_c3 : Prop :=
  ∀ (ι : Type) (S : Finset ι) (EP EM w : ι → ℝ), (∀ i ∈ S, 0 ≤ w i) → LE.le (α := ℝ) (∑ i ∈ S, w i * Min.min (EP i) (EM i)) (∑ i ∈ S, w i * EP i) ∧ LE.le (α := ℝ) (∑ i ∈ S, w i * Min.min (EP i) (EM i)) (∑ i ∈ S, w i * EM i)

def E03_8_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'),
    R.Progressive →
      ∀ (case : W.Being → ℝ),
        (∀ b ∈ R.parties, 0 ≤ case b) →
          ∀ (εP εM κ π β : ℝ),
            εM - εP ≤ κ * (1 - π) * β →
              (∀ b ∈ R.parties,
                  Lex.Courts.mass C R.wrong b = (εP + κ * β) * case b ∧
                    Lex.Courts.mass C R.wrong' b = (εM + κ * π * β) * case b) →
                R.burden < (κ * (1 - π) * β - (εM - εP)) * R.stake case → C.Superior l' l

def E03_8 : Prop :=
  E03_8_c1 ∧ E03_8_c2 ∧ E03_8_c3 ∧ E03_8_c4

theorem E03_8_holds : E03_8 := by
  unfold E03_8
  exact ⟨(by unfold E03_8_c1; exact @Lex.Adjudication.lay_lowers_iff), (by unfold E03_8_c2; exact @Lex.Adjudication.lay_raises_of), (by unfold E03_8_c3; exact @Lex.Adjudication.placement_best), (by unfold E03_8_c4; exact @Lex.Adjudication.lay_superior)⟩

def E03_9_c1 : Prop :=
  ∀ (ρ : ℝ), 0 < ρ → ρ < 1 / 2 → 1 - Lex.Majority.jury (1 - ρ) 1 < ρ

def E03_9_c2 : Prop :=
  ∀ (εP εM κ π β : ℝ), εM + κ * π * β < εP + κ * β ↔ εM - εP < κ * (1 - π) * β

def E03_9_c3 : Prop :=
  ∀ (e₀ β κ p δ : ℝ), e₀ + δ + p * β < e₀ + κ * β ↔ δ < (κ - p) * β

def E03_9_c4 : Prop :=
  ∀ (eG eS κG κS β r : ℝ), eS + κS * β * (1 - r) < eG + κG * β ↔ (κS * (1 - r) - κG) * β < eG - eS

def E03_9_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'),
    R.Progressive →
      ∀ (case : W.Being → ℝ),
        (∀ b ∈ R.parties, 0 ≤ case b) →
          ∀ (εP εM κ π β : ℝ),
            εM - εP ≤ κ * (1 - π) * β →
              (∀ b ∈ R.parties,
                  Lex.Courts.mass C R.wrong b = (εP + κ * β) * case b ∧
                    Lex.Courts.mass C R.wrong' b = (εM + κ * π * β) * case b) →
                R.burden < (κ * (1 - π) * β - (εM - εP)) * R.stake case → C.Superior l' l

def E03_9 : Prop :=
  E03_9_c1 ∧ E03_9_c2 ∧ E03_9_c3 ∧ E03_9_c4 ∧ E03_9_c5

theorem E03_9_holds : E03_9 := by
  unfold E03_9
  exact ⟨(by unfold E03_9_c1; exact @Lex.Adjudication.lay_panel_capture), (by unfold E03_9_c2; exact @Lex.Adjudication.lay_lowers_iff), (by unfold E03_9_c3; exact @Lex.Adjudication.lot_better_iff), (by unfold E03_9_c4; exact @Lex.Adjudication.special_lowers_iff), (by unfold E03_9_c5; exact @Lex.Adjudication.lay_superior)⟩

def E03_10_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (E E' : ℝ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = E * case b ∧ Lex.Courts.mass C R.wrong' b = E' * case b) → E' ≤ E → R.burden < (E - E') * R.stake case → l' ∈ C.feasible → ¬C.Justified l

def E03_10_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l') (case : W.Being → ℝ) (E E' : ℝ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = E * case b ∧ Lex.Courts.mass C R.wrong' b = E' * case b) → E < E' → 0 < R.stake case → ¬C.Superior l' l

def E03_10_c3 : Prop :=
  ∀ (q : ℝ) (m : ℕ), Lex.Adjudication.corrRight 1 q m = Lex.Majority.jury q 0

def E03_10_c4 : Prop :=
  ∀ (q ρ : ℝ), 1 / 2 < q → q < 1 → ∀ (m : ℕ), 1 ≤ m → ρ < 1 → Lex.Adjudication.corrRight 1 q m < Lex.Adjudication.corrRight ρ q m

def E03_10_c5 : Prop :=
  ∀ (e e' : ℝ), e ≤ 1 → 0 ≤ e' → ¬Lex.Courts.errAfter e 0 e' 1 < Lex.Courts.errAfter e 0 e' 0

def E03_10 : Prop :=
  E03_10_c1 ∧ E03_10_c2 ∧ E03_10_c3 ∧ E03_10_c4 ∧ E03_10_c5

theorem E03_10_holds : E03_10 := by
  unfold E03_10
  exact ⟨(by unfold E03_10_c1; exact @Lex.Adjudication.ai_bar_not_justified), (by unfold E03_10_c2; exact @Lex.Courts.Reform.not_superior_of_raises), (by unfold E03_10_c3; exact @Lex.Adjudication.corrRight_one), (by unfold E03_10_c4; exact @Lex.Adjudication.diverse_beats_copies), (by unfold E03_10_c5; exact @Lex.Adjudication.copy_review_useless)⟩

def E03_11_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lF : C.Law) (h : Lex.ResidueRules.AppealOption C lA lF), (∃ s b, 0 < h.gain s b) → C.Superior lA lF

def E03_11_c2 : Prop :=
  ∀ (ι : Type) (U S : Finset ι) (g : ι → ℝ), S ⊆ U → LE.le (α := ℝ) (∑ i ∈ S, g i) (∑ i ∈ U with 0 < g i, g i)

def E03_11_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) (inst : DecidableEq E) (T : Lex.DueProcess.Trial C E), T.Severe → 0 < T.cost₂ id → ∀ (r : Finset E) (retried : E), retried ∈ r → 0 < T.pG retried + T.pI retried → T.post retried < T.tOf id → ¬C.Justified (T.law r)

def E03_11 : Prop :=
  E03_11_c1 ∧ E03_11_c2 ∧ E03_11_c3

theorem E03_11_holds : E03_11 := by
  unfold E03_11
  exact ⟨(by unfold E03_11_c1; exact @Lex.ResidueRules.AppealOption.superior), (by unfold E03_11_c2; exact @Lex.MinChoices.screen_best), (by unfold E03_11_c3; exact @Lex.CriminalProcedure.retry_not_justified)⟩

def E03_12_c1 : Prop :=
  ∀ (p c₁ c₂ h : ℝ), 0 < c₁ + c₂ → (0 < Lex.CriminalProcedure.reopenGain p c₁ c₂ h ↔ Lex.CriminalProcedure.reopenThr c₁ c₂ h < p)

def E03_12_c2 : Prop :=
  ∀ (c₁ c₂ h : ℝ), 0 < c₁ + c₂ → 0 < h → c₁ / (c₁ + c₂) < Lex.CriminalProcedure.reopenThr c₁ c₂ h

def E03_12_c3 : Prop :=
  ∀ (c₁ c₂ h c₂' : ℝ), 0 < c₁ + c₂ → 0 < c₁ + h → c₂ < c₂' → Lex.CriminalProcedure.reopenThr c₁ c₂' h < Lex.CriminalProcedure.reopenThr c₁ c₂ h

def E03_12 : Prop :=
  E03_12_c1 ∧ E03_12_c2 ∧ E03_12_c3

theorem E03_12_holds : E03_12 := by
  unfold E03_12
  exact ⟨(by unfold E03_12_c1; exact @Lex.CriminalProcedure.reopen_iff), (by unfold E03_12_c2; exact @Lex.CriminalProcedure.tStar_lt_reopenThr), (by unfold E03_12_c3; exact @Lex.CriminalProcedure.reopenThr_anti_harm)⟩

def E03_13_c1 : Prop :=
  ∀ (p c₁ c₂ : ℝ), 0 < c₁ + c₂ → (0 < (1 - p) * c₁ - p * c₂ ↔ p < c₁ / (c₁ + c₂))

def E03_13_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) (inst : DecidableEq E) (T : Lex.DueProcess.Trial C E), T.Severe → 0 < T.cost₂ id → ∀ (r : Finset E) (record : E), record ∈ r → 0 < T.pG record + T.pI record → T.post record < T.tOf id → ¬C.Justified (T.law r)

def E03_13_c3 : Prop :=
  ∀ (e B c : ℝ), e < 1 → ∀ (n : ℕ), Lex.CriminalProcedure.retryValue e B c n < Lex.CriminalProcedure.retryValue e B c (n + 1) ↔ Lex.CriminalProcedure.retryValue e B c 0 < Lex.CriminalProcedure.retryValue e B c 1

def E03_13 : Prop :=
  E03_13_c1 ∧ E03_13_c2 ∧ E03_13_c3

theorem E03_13_holds : E03_13 := by
  unfold E03_13
  exact ⟨(by unfold E03_13_c1; exact @Lex.CriminalProcedure.setAside_iff), (by unfold E03_13_c2; exact @Lex.CriminalProcedure.keep_conviction_not_justified), (by unfold E03_13_c3; exact @Lex.CriminalProcedure.relitigate_more_iff)⟩

def E03_14_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (p d d' : ℝ), 0 ≤ p → d ≤ d' → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = p * (1 - d) * case b ∧ Lex.Courts.mass C R.wrong' b = p * (1 - d') * case b) → R.burden < p * (d' - d) * R.stake case → C.Superior l' l

def E03_14_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e r r' e' : ℝ), 0 ≤ e → r ≤ r' → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.Courts.errAfter e r e' 1 * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.Courts.errAfter e r' e' 1 * case b) → R.burden < e * (r' - r) * R.stake case → C.Superior l' l

def E03_14_c3 : Prop :=
  ∀ (v k k' : ℝ), (1 - k) * v - (1 - k') * v = (k' - k) * v

def E03_14_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (j : W.Being), W.actor j → C.selfish s j → ∀ (wrong merits : C.Action) (b₀ μ d V : ℝ), C.payoffIf l s j wrong = b₀ + μ - d * V → C.payoffIf l s j merits = b₀ → μ < d * V → C.act l s j ≠ wrong

def E03_14_c5 : Prop :=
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

def E03_14 : Prop :=
  E03_14_c1 ∧ E03_14_c2 ∧ E03_14_c3 ∧ E03_14_c4 ∧ E03_14_c5

theorem E03_14_holds : E03_14 := by
  unfold E03_14
  exact ⟨(by unfold E03_14_c1; exact @Lex.Adjudication.publicity_superior), (by unfold E03_14_c2; exact @Lex.Adjudication.reasons_superior), (by unfold E03_14_c3; exact @Lex.Adjudication.publication_gap), (by unfold E03_14_c4; exact @Lex.Adjudication.publicity_deters), (by unfold E03_14_c5; exact @Lex.Courts.insulation_superior)⟩

def E03_15_c1 : Prop :=
  ∀ (e : ℝ), e * (1 - e) + (1 - e) * e = 2 * e * (1 - e)

def E03_15_c2 : Prop :=
  ∀ (e : ℝ), 0 < e → e < 1 → 0 < 2 * e * (1 - e)

def E03_15_c3 : Prop :=
  ∀ (e : ℝ), e * 1 + (1 - e) * 0 = e ∧ e * 0 + (1 - e) * 0 = 0

def E03_15_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law), (∀ (s : C.State) (b : W.Being), C.welfare l s b ≤ C.welfare l' s b) → (∃ s b, C.welfare l s b < C.welfare l' s b) → C.Superior l' l

def E03_15_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (π : ℝ), 1 / 2 ≤ π → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = π * case b ∧ Lex.Courts.mass C R.wrong' b = (1 - π) * case b) → R.burden < (2 * π - 1) * R.stake case → C.Superior l' l

def E03_15 : Prop :=
  E03_15_c1 ∧ E03_15_c2 ∧ E03_15_c3 ∧ E03_15_c4 ∧ E03_15_c5

theorem E03_15_holds : E03_15 := by
  unfold E03_15
  exact ⟨(by unfold E03_15_c1; exact @Lex.Adjudication.inconsistency_eq), (by unfold E03_15_c2; exact @Lex.Adjudication.inconsistency_pos), (by unfold E03_15_c3; exact @Lex.Adjudication.precedent_same_rate), (by unfold E03_15_c4; exact @Lex.Adjudication.precedent_superior), (by unfold E03_15_c5; exact @Lex.Adjudication.overrule_superior)⟩

def E03_16_c1 : Prop :=
  ∀ (eG eS κG κS β r : ℝ), eG + κG * β - (eS + κS * β * (1 - r)) = eG - eS - (κS * (1 - r) - κG) * β

def E03_16_c2 : Prop :=
  ∀ (eG eS κG κS β r : ℝ), eS + κS * β * (1 - r) < eG + κG * β ↔ (κS * (1 - r) - κG) * β < eG - eS

def E03_16_c3 : Prop :=
  ∀ (eS κS β r r' : ℝ), 0 ≤ β → 0 ≤ κS → r ≤ r' → eS + κS * β * (1 - r') ≤ eS + κS * β * (1 - r)

def E03_16_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (eG eS κG κS β r : ℝ), (κS * (1 - r) - κG) * β ≤ eG - eS → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (eG + κG * β) * case b ∧ Lex.Courts.mass C R.wrong' b = (eS + κS * β * (1 - r)) * case b) → R.burden < (eG - eS - (κS * (1 - r) - κG) * β) * R.stake case → C.Superior l' l

def E03_16 : Prop :=
  E03_16_c1 ∧ E03_16_c2 ∧ E03_16_c3 ∧ E03_16_c4

theorem E03_16_holds : E03_16 := by
  unfold E03_16
  exact ⟨(by unfold E03_16_c1; exact @Lex.Adjudication.special_gap), (by unfold E03_16_c2; exact @Lex.Adjudication.special_lowers_iff), (by unfold E03_16_c3; exact @Lex.Adjudication.review_widens), (by unfold E03_16_c4; exact @Lex.Adjudication.special_superior)⟩

def E03_17_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ), C.Exception lS lR o G A hon → ∀ (lo hi : ℝ), C.Banded lS lR lo hi → lo < hi → (∀ (s : C.State), ¬C.bad s o → hon s ≤ 0) → 0 < A → lR ∈ C.feasible → C.Superior lR lS ∧ ¬C.Justified lS

def E03_17_c2 : Prop :=
  ∀ (m r r' f : ℝ), 0 ≤ f → r ≤ r' → Lex.Policing.abusePay m r f < 0 → Lex.Policing.abusePay m r' f < 0

def E03_17_c3 : Prop :=
  ∀ (m f : ℝ), 0 < m → 0 < Lex.Policing.abusePay m 0 f

def E03_17_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) (inst : DecidableEq E) (inst_1 : Fintype E) (T : Lex.DueProcess.Trial C E) (φ : ℝ → ℝ) (e : E), T.pG e * Lex.Criminal.PI T = T.pI e * Lex.Criminal.PG T → 0 < T.pG e + T.pI e → 0 < Lex.Criminal.PG T + Lex.Criminal.PI T → (0 < T.net φ e ↔ 0 < T.cost₂ φ * Lex.Criminal.PG T - T.cost₁ φ * Lex.Criminal.PI T)

def E03_17_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) (inst : DecidableEq E) (inst_1 : Fintype E) (T : Lex.DueProcess.Trial C E) (φ : ℝ → ℝ) (e : E), T.pG e * Lex.Criminal.PI T = T.pI e * Lex.Criminal.PG T → 0 < T.pG e + T.pI e → 0 < Lex.Criminal.PG T + Lex.Criminal.PI T → (0 < T.net φ e ↔ 0 < T.cost₂ φ * Lex.Criminal.PG T - T.cost₁ φ * Lex.Criminal.PI T)

def E03_17 : Prop :=
  E03_17_c1 ∧ E03_17_c2 ∧ E03_17_c3 ∧ E03_17_c4 ∧ E03_17_c5

theorem E03_17_holds : E03_17 := by
  unfold E03_17
  exact ⟨(by unfold E03_17_c1; exact @Lex.Policing.coercion_rule_superior), (by unfold E03_17_c2; exact @Lex.Policing.recording_deters_more), (by unfold E03_17_c3; exact @Lex.Policing.unrecorded_undeters), (by unfold E03_17_c4; exact @Lex.Policing.coerced_statement_worthless), (by unfold E03_17_c5; exact @Lex.Evidence.coerced_worthless)⟩

def E03_18_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (lP lW : C.Law) (R : Lex.Checks.Remedy C holder lP lW), R.Progressive → R.Worth → C.Superior lW lP ∧ (lW ∈ C.feasible → ¬C.Justified lP)

def E03_18_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (lP lW : C.Law) (R : Lex.Checks.Remedy C holder lP lW), (∀ (s : C.State), C.bad s (holder R.acting) → C.bad s (holder R.checking)) → ¬C.Superior lW lP

def E03_18_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (p r₀ rₐ : ℝ), 0 ≤ p → r₀ ≤ rₐ → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = p * (1 - r₀) * case b ∧ Lex.Courts.mass C R.wrong' b = p * (1 - rₐ) * case b) → R.burden < p * (rₐ - r₀) * R.stake case → C.Superior l' l

def E03_18 : Prop :=
  E03_18_c1 ∧ E03_18_c2 ∧ E03_18_c3

theorem E03_18_holds : E03_18 := by
  unfold E03_18
  exact ⟨(by unfold E03_18_c1; exact @Lex.Policing.warrant_superior), (by unfold E03_18_c2; exact @Lex.Checks.dependent_warrant_not_superior), (by unfold E03_18_c3; exact @Lex.NationalSecurity.advocate_superior)⟩

def E03_19_c1 : Prop :=
  ∀ (g ρ₀ d P : ℝ), ρ₀ * P ≤ g → g < Lex.NationalSecurity.detection ρ₀ 1 d * P → ¬g - ρ₀ * P < 0 ∧ g - Lex.NationalSecurity.detection ρ₀ 1 d * P < 0

def E03_19_c2 : Prop :=
  ∀ (ρ₀ d n n' : ℝ), ρ₀ ≤ 1 → 0 ≤ d → n ≤ n' → Lex.NationalSecurity.detection ρ₀ n d ≤ Lex.NationalSecurity.detection ρ₀ n' d

def E03_19_c3 : Prop :=
  ∀ (g ρ P : ℝ), g - ρ * P < 0 ↔ g < ρ * P

def E03_19 : Prop :=
  E03_19_c1 ∧ E03_19_c2 ∧ E03_19_c3

theorem E03_19_holds : E03_19 := by
  unfold E03_19
  exact ⟨(by unfold E03_19_c1; exact @Lex.NationalSecurity.notification_deters), (by unfold E03_19_c2; exact @Lex.NationalSecurity.detection_mono), (by unfold E03_19_c3; exact @Lex.NationalSecurity.abuse_deterred_iff)⟩

def E03_20_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (p r₀ rₐ : ℝ), 0 ≤ p → r₀ ≤ rₐ → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = p * (1 - r₀) * case b ∧ Lex.Courts.mass C R.wrong' b = p * (1 - rₐ) * case b) → R.burden < p * (rₐ - r₀) * R.stake case → l' ∈ C.feasible → ¬C.Justified l

def E03_20_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (p r₀ rₐ : ℝ), 0 ≤ p → r₀ ≤ rₐ → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = p * (1 - r₀) * case b ∧ Lex.Courts.mass C R.wrong' b = p * (1 - rₐ) * case b) → R.burden < p * (rₐ - r₀) * R.stake case → C.Superior l' l

def E03_20_c3 : Prop :=
  ∀ (p r₀ rₐ : ℝ), 0 ≤ p → r₀ ≤ rₐ → p * (1 - rₐ) ≤ p * (1 - r₀)

def E03_20_c4 : Prop :=
  ∀ (p r L qa qd H : ℝ), qa < qd → 0 < H → Lex.NationalSecurity.procCost p r L qa H < Lex.NationalSecurity.procCost p r L qd H

def E03_20_c5 : Prop :=
  ∀ (p r₀ rₐ L qa H : ℝ), Lex.NationalSecurity.procCost p rₐ L qa H < Lex.NationalSecurity.procCost p r₀ L 0 H ↔ qa * H < p * (rₐ - r₀) * L

def E03_20 : Prop :=
  E03_20_c1 ∧ E03_20_c2 ∧ E03_20_c3 ∧ E03_20_c4 ∧ E03_20_c5

theorem E03_20_holds : E03_20 := by
  unfold E03_20
  exact ⟨(by unfold E03_20_c1; exact @Lex.NationalSecurity.exparte_not_justified), (by unfold E03_20_c2; exact @Lex.NationalSecurity.advocate_superior), (by unfold E03_20_c3; exact @Lex.NationalSecurity.advocate_rate_le), (by unfold E03_20_c4; exact @Lex.NationalSecurity.advocate_beats_disclosure), (by unfold E03_20_c5; exact @Lex.NationalSecurity.advocate_beats_exparte_iff)⟩

def E03_21_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (p r₀ rₐ : ℝ), 0 ≤ p → r₀ ≤ rₐ → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = p * (1 - r₀) * case b ∧ Lex.Courts.mass C R.wrong' b = p * (1 - rₐ) * case b) → R.burden < p * (rₐ - r₀) * R.stake case → C.Superior l' l

def E03_21_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (p r₀ rₐ : ℝ), 0 ≤ p → r₀ ≤ rₐ → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = p * (1 - r₀) * case b ∧ Lex.Courts.mass C R.wrong' b = p * (1 - rₐ) * case b) → R.burden < p * (rₐ - r₀) * R.stake case → l' ∈ C.feasible → ¬C.Justified l

def E03_21_c3 : Prop :=
  ∀ (φ : ℝ → ℝ),
    Lex.Chooser φ → ∀ (θ : ℝ), 0 ≤ θ → θ ≤ 1 → ∀ (w L : ℝ), θ * φ (w - L) + (1 - θ) * φ w ≤ φ (w - θ * L)

def E03_21_c4 : Prop :=
  ∀ (ι : Type) (I A : Finset ι), A ⊆ I → ∀ (v L : ι → ℝ), ∑ i ∈ A, (v i - L i) ≤ ∑ i ∈ I with L i < v i, (v i - L i)

def E03_21 : Prop :=
  E03_21_c1 ∧ E03_21_c2 ∧ E03_21_c3 ∧ E03_21_c4

theorem E03_21_holds : E03_21 := by
  unfold E03_21
  exact ⟨(by unfold E03_21_c1; exact @Lex.NationalSecurity.advocate_superior), (by unfold E03_21_c2; exact @Lex.NationalSecurity.exparte_not_justified), (by unfold E03_21_c3; exact @Lex.NationalSecurity.spread_prefers), (by unfold E03_21_c4; exact @Lex.NationalSecurity.compensated_invocation)⟩

def E03_22_c1 : Prop :=
  ∀ (p f ε : ℝ), Lex.NationalSecurity.wrongRate p f 0 ≤ ε ↔ p * f ≤ ε

def E03_22_c2 : Prop :=
  ∀ (p f r ε : ℝ), 0 < p * f → (Lex.NationalSecurity.wrongRate p f r ≤ ε ↔ 1 - ε / (p * f) ≤ r)

def E03_22 : Prop :=
  E03_22_c1 ∧ E03_22_c2

theorem E03_22_holds : E03_22 := by
  unfold E03_22
  exact ⟨(by unfold E03_22_c1; exact @Lex.NationalSecurity.untested_meets_iff), (by unfold E03_22_c2; exact @Lex.NationalSecurity.tested_meets_iff)⟩

def E03_23_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lM : C.Law) (R : Lex.Courts.Reform C lD lM), R.Progressive → R.Lowers → R.burden < R.gain → C.Superior lM lD

def E03_23_c2 : Prop :=
  ∀ (p m k D κ : ℝ), Lex.CriminalProcedure.lossChecked p m k D κ < p * D ↔ κ < p * m * k * D

def E03_23_c3 : Prop :=
  ∀ (p k : ℝ), 0 < p → p < 1 → 0 < k → p * (p + (1 - p) * (1 - k)) < p

def E03_23_c4 : Prop :=
  ∀ (p q : ℝ), 0 < p → 0 < q → p * (1 - q) < p

def E03_23 : Prop :=
  E03_23_c1 ∧ E03_23_c2 ∧ E03_23_c3 ∧ E03_23_c4

theorem E03_23_holds : E03_23 := by
  unfold E03_23
  exact ⟨(by unfold E03_23_c1; exact @Lex.CriminalProcedure.compel_superior), (by unfold E03_23_c2; exact @Lex.CriminalProcedure.checked_lt_unchecked_iff), (by unfold E03_23_c3; exact @Lex.CriminalProcedure.second_holder_lowers), (by unfold E03_23_c4; exact @Lex.CriminalProcedure.private_prosecution_lowers)⟩

def E03_24_c1 : Prop :=
  ∀ (p m k D κ S : ℝ), Lex.CriminalProcedure.lossChecked p m k D κ < S ↔ p * (1 - m * k) * D + κ < S

def E03_24 : Prop :=
  E03_24_c1

theorem E03_24_holds : E03_24 := by
  unfold E03_24
  exact (by unfold E03_24_c1; exact @Lex.CriminalProcedure.checked_lt_mandatory_iff)

def E03_25_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (pr : W.Being), W.actor pr → C.selfish s pr → ∀ (prosecute drop : C.Action), C.payoffIf l s pr prosecute < C.payoffIf l s pr drop → C.act l s pr ≠ prosecute

def E03_25_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (j : W.Being), W.actor j → C.selfish s j → ∀ (merits : C.Action), (∀ (a : C.Action), a ≠ merits → C.payoffIf l s j a < C.payoffIf l s j merits) → C.act l s j = merits

def E03_25 : Prop :=
  E03_25_c1 ∧ E03_25_c2

theorem E03_25_holds : E03_25 := by
  unfold E03_25
  exact ⟨(by unfold E03_25_c1; exact @Lex.CriminalProcedure.dependent_prosecutor), (by unfold E03_25_c2; exact @Lex.Courts.merits_of_insulated)⟩

def E03_26_c1 : Prop :=
  ∀ (π H D : ℝ), 0 < D + H → (0 < Lex.CriminalProcedure.detainGain π H D ↔ D / (D + H) < π)

def E03_26_c2 : Prop :=
  ∀ (π H D : ℝ), H = 0 → 0 ≤ D → π ≤ 1 → Lex.CriminalProcedure.detainGain π H D ≤ 0

def E03_26_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lBail lDet : C.Law), lBail ∈ C.feasible → C.act lBail = C.act lDet → (∀ (s : C.State) (b : W.Being), L.burden lBail s b ≤ L.burden lDet s b) → (∀ (s : C.State) (b : W.Being), L.receipt lDet s b ≤ L.receipt lBail s b) → (∃ s b, L.burden lBail s b < L.burden lDet s b) → ¬C.Justified lDet

def E03_26_c4 : Prop :=
  ∀ (H D c₁ c₂ : ℝ), 0 < D + H → 0 < c₁ + c₂ → (D / (D + H) ≤ c₁ / (c₁ + c₂) ↔ D * c₂ ≤ H * c₁)

def E03_26 : Prop :=
  E03_26_c1 ∧ E03_26_c2 ∧ E03_26_c3 ∧ E03_26_c4

theorem E03_26_holds : E03_26 := by
  unfold E03_26
  exact ⟨(by unfold E03_26_c1; exact @Lex.CriminalProcedure.detain_iff), (by unfold E03_26_c2; exact @Lex.CriminalProcedure.detain_needs_risk), (by unfold E03_26_c3; exact @Lex.CriminalProcedure.detention_not_justified), (by unfold E03_26_c4; exact @Lex.CriminalProcedure.detThr_le_tStar_iff)⟩

def E03_27_c1 : Prop :=
  ∀ (A₁ A₂ B₀ F : ℝ), A₁ < B₀ → B₀ ≤ A₂ → F ≤ A₁ → Lex.CriminalProcedure.Detained A₁ B₀ ∧ ¬Lex.CriminalProcedure.Detained A₂ B₀ ∧ ¬Lex.CriminalProcedure.Detained A₁ F ∧ ¬Lex.CriminalProcedure.Detained A₂ F ∧ ¬Lex.CriminalProcedure.Flees F F

def E03_27_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lScaled lUniform : C.Law), lScaled ∈ C.feasible → C.act lScaled = C.act lUniform → (∀ (s : C.State) (b : W.Being), L.burden lScaled s b ≤ L.burden lUniform s b) → (∀ (s : C.State) (b : W.Being), L.receipt lUniform s b ≤ L.receipt lScaled s b) → (∃ s b, L.burden lScaled s b < L.burden lUniform s b) → ¬C.Justified lUniform

def E03_27_c3 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (A₁ A₂ B f : ℝ), A₁ ≤ A₂ → 0 ≤ B → f ≤ φ A₂ - φ (A₂ - B) → f ≤ φ A₁ - φ (A₁ - B)

def E03_27_c4 : Prop :=
  ∀ (F B i : ℝ), 0 ≤ i → ¬Lex.CriminalProcedure.Flees F B → i * F ≤ i * B

def E03_27 : Prop :=
  E03_27_c1 ∧ E03_27_c2 ∧ E03_27_c3 ∧ E03_27_c4

theorem E03_27_holds : E03_27 := by
  unfold E03_27
  exact ⟨(by unfold E03_27_c1; exact @Lex.CriminalProcedure.uniform_detains_poor), (by unfold E03_27_c2; exact @Lex.CriminalProcedure.uniform_bond_not_justified), (by unfold E03_27_c3; exact @Lex.CriminalProcedure.deters_poorer), (by unfold E03_27_c4; exact @Lex.CriminalProcedure.least_bond)⟩

def E03_28_c1 : Prop :=
  ∀ (E : Type) (inst : Fintype E) (pG pI : E → ℝ) (g₀ g₁ i x t qN qR c₀ : ℝ), 0 ≤ g₀ → 0 ≤ g₁ → 0 < i → x < 1 → qN < 1 → c₀ < x + (1 - x) * qR → (∀ (e : E), 0 ≤ pG e) → (∀ (e : E), 0 < pI e) → x + (1 - x) * qN < 1 ∧ c₀ < x + (1 - x) * qR ∧ LE.le (α := ℝ) (∑ e ∈ Lex.Evidence.convSet pG pI g₀ i t, pI e) (∑ e ∈ Lex.Evidence.convSet pG pI (g₀ + (1 - x) * g₁) i t, pI e)

def E03_28_c2 : Prop :=
  ∀ (E : Type) (inst : Fintype E) (pG pI : E → ℝ) (g₀ g₁ i x t : ℝ), 0 ≤ g₀ → 0 ≤ g₁ → 0 < i → x < 1 → (∀ (e : E), 0 ≤ pG e) → (∀ (e : E), 0 < pI e) → ∀ (e : E), e ∈ Lex.Evidence.convSet pG pI (g₀ + (1 - x) * g₁) i t → e ∉ Lex.Evidence.convSet pG pI g₀ i t → LT.lt (α := ℝ) (∑ e ∈ Lex.Evidence.convSet pG pI g₀ i t, pI e) (∑ e ∈ Lex.Evidence.convSet pG pI (g₀ + (1 - x) * g₁) i t, pI e)

def E03_28_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (V : Lex.DueProcess.Verdicts C l l'), V.OffBad → V.Severe → 0 ≤ V.dG → (C.chance V.victim * V.harm - C.chance V.accused * V.pen) * V.dG < C.chance V.accused * V.pen * V.dI → C.Superior l' l

def E03_28 : Prop :=
  E03_28_c1 ∧ E03_28_c2 ∧ E03_28_c3

theorem E03_28_holds : E03_28 := by
  unfold E03_28
  exact ⟨(by unfold E03_28_c1; exact @Lex.Evidence.seidmann_stein), (by unfold E03_28_c2; exact @Lex.Evidence.seidmann_stein_strict), (by unfold E03_28_c3; exact @Lex.DueProcess.Verdicts.silence_superior)⟩

def E03_29_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) (inst : DecidableEq E) (T : Lex.DueProcess.Trial C E), T.Severe → 0 < T.cost₂ id → ∀ (r : Finset E) (plea : E), plea ∈ r → 0 < T.pG plea + T.pI plea → ∀ (prior : ℝ), T.post plea ≤ prior → prior < T.tOf id → ¬C.Justified (T.law r)

def E03_29_c2 : Prop :=
  ∀ (π : ℝ), Lex.CriminalProcedure.postOf π 1 = π

def E03_29_c3 : Prop :=
  ∀ (P e S : ℝ), 0 < e → P / e < S → Lex.CriminalProcedure.Pleads P e S

def E03_29_c4 : Prop :=
  ∀ (e S δ : ℝ), 0 < S → (Lex.CriminalProcedure.Pleads ((1 - δ) * S) e S ↔ 1 - e < δ)

def E03_29_c5 : Prop :=
  ∀ (e S δ : ℝ), 0 < S → δ ≤ 1 - e → ¬Lex.CriminalProcedure.Pleads ((1 - δ) * S) e S

def E03_29_c6 : Prop :=
  ∀ (P g e S : ℝ), Lex.CriminalProcedure.Pleads P g S ∧ ¬Lex.CriminalProcedure.Pleads P e S ↔ e * S ≤ P ∧ P < g * S

def E03_29_c7 : Prop :=
  ∀ (P S w : ℝ), P < S → 0 ≤ S → Min.min (w - S) w < w - P

def E03_29_c8 : Prop :=
  ∀ (e S c δ : ℝ), 0 < S → (¬Lex.CounterCourts.PleadsC ((1 - δ) * S) e S c ↔ δ ≤ 1 - e - c / S)

def E03_29_c9 : Prop :=
  ∀ (e S c : ℝ), 0 < c → Lex.CounterCourts.PleadsC ((1 - (1 - e)) * S) e S c ∧ ¬Lex.CriminalProcedure.Pleads ((1 - (1 - e)) * S) e S

def E03_29 : Prop :=
  E03_29_c1 ∧ E03_29_c2 ∧ E03_29_c3 ∧ E03_29_c4 ∧ E03_29_c5 ∧ E03_29_c6 ∧ E03_29_c7 ∧ E03_29_c8 ∧ E03_29_c9

theorem E03_29_holds : E03_29 := by
  unfold E03_29
  exact ⟨(by unfold E03_29_c1; exact @Lex.CriminalProcedure.pooling_plea_not_justified), (by unfold E03_29_c2; exact @Lex.CriminalProcedure.pooling_post), (by unfold E03_29_c3; exact @Lex.CriminalProcedure.trial_penalty_induces), (by unfold E03_29_c4; exact @Lex.CriminalProcedure.innocent_pleads_iff), (by unfold E03_29_c5; exact @Lex.CriminalProcedure.cap_keeps_innocent), (by unfold E03_29_c6; exact @Lex.CriminalProcedure.screens_iff), (by unfold E03_29_c7; exact @Lex.CriminalProcedure.maximin_pleads), (by unfold E03_29_c8; exact @Lex.CounterCourts.plea_cap_with_cost_iff), (by unfold E03_29_c9; exact @Lex.CounterCourts.plea_cap_fails_with_trial_cost)⟩

def E03_30_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lAdh lSep : C.Law), lAdh ∈ C.feasible → C.act lAdh = C.act lSep → (∀ (s : C.State) (b : W.Being), L.burden lAdh s b ≤ L.burden lSep s b) → (∀ (s : C.State) (b : W.Being), L.receipt lSep s b ≤ L.receipt lAdh s b) → (∃ s b, L.burden lAdh s b < L.burden lSep s b) → ¬C.Justified lSep

def E03_30 : Prop :=
  E03_30_c1

theorem E03_30_holds : E03_30 := by
  unfold E03_30
  exact (by unfold E03_30_c1; exact @Lex.CriminalProcedure.separate_trial_not_justified)

def E03_31_c1 : Prop :=
  ∀ (k εA εC σ : ℝ), k + εC * σ < εA * σ ↔ k < (εA - εC) * σ

def E03_31_c2 : Prop :=
  ∀ (g q S : ℝ), 0 < g → g < q * S → g - 0 > 0 ∧ g - q * S < 0

def E03_31_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lGuard lPunish : C.Law), lGuard ∈ C.feasible → C.act lGuard = C.act lPunish → (∀ (s : C.State) (b : W.Being), L.burden lGuard s b ≤ L.burden lPunish s b) → (∀ (s : C.State) (b : W.Being), L.receipt lPunish s b ≤ L.receipt lGuard s b) → (∃ s b, L.burden lGuard s b < L.burden lPunish s b) → ¬C.Justified lPunish

def E03_31 : Prop :=
  E03_31_c1 ∧ E03_31_c2 ∧ E03_31_c3

theorem E03_31_holds : E03_31 := by
  unfold E03_31
  exact ⟨(by unfold E03_31_c1; exact @Lex.CriminalProcedure.capacity_test_iff), (by unfold E03_31_c2; exact @Lex.CriminalProcedure.exempt_undeterred), (by unfold E03_31_c3; exact @Lex.CriminalProcedure.punish_incapable_not_justified)⟩

def E03_32_c1 : Prop :=
  ∀ (g p S : ℝ), 0 < g → p * (1 - 1) * S < g

def E03_32_c2 : Prop :=
  ∀ (g p e S : ℝ), 0 < g - p * (1 - e) * S ↔ p * (1 - e) * S < g

def E03_32_c3 : Prop :=
  ∀ (p e e' S : ℝ), 0 ≤ p → 0 ≤ S → e ≤ e' → p * (1 - e') * S ≤ p * (1 - e) * S

def E03_32_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (B : Lex.Evidence.Burden C), B.PV < B.PN → C.Superior B.onClaimant B.onDefendant

def E03_32 : Prop :=
  E03_32_c1 ∧ E03_32_c2 ∧ E03_32_c3 ∧ E03_32_c4

theorem E03_32_holds : E03_32 := by
  unfold E03_32
  exact ⟨(by unfold E03_32_c1; exact @Lex.Defences.claim_alone_undeters), (by unfold E03_32_c2; exact @Lex.Defences.feign_offends_iff), (by unfold E03_32_c3; exact @Lex.Defences.deterrence_falls_with_feigning), (by unfold E03_32_c4; exact @Lex.Defences.incapacity_burden)⟩

def E03_33_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (L : C.Ledger) (lLim lOpen : C.Law), lLim ∈ C.feasible → C.act lLim = C.act lOpen → (∀ (s : C.State) (b : W.Being), L.burden lLim s b ≤ L.burden lOpen s b) → (∀ (s : C.State) (b : W.Being), L.receipt lOpen s b ≤ L.receipt lLim s b) → (∃ s b, L.burden lLim s b < L.burden lOpen s b) → ¬C.Justified lOpen

def E03_33_c2 : Prop :=
  ∀ (Er D H β : ℝ) (err : ℕ → ℝ), 0 ≤ β → β < 1 → ∀ (e₀ : ℝ), (∀ (τ : ℕ), e₀ ≤ err τ) → 0 ≤ Er → 0 < Er * e₀ → ∀ᶠ (τ : ℕ) in Filter.atTop, ¬Lex.CriminalProcedure.OpenPays Er D H β err τ

def E03_33_c3 : Prop :=
  ∀ (D : ℕ → ℝ), Antitone D → ∀ (N : ℕ), ∃ T ≤ N, ∀ t < N, 0 < D t ↔ t < T

def E03_33 : Prop :=
  E03_33_c1 ∧ E03_33_c2 ∧ E03_33_c3

theorem E03_33_holds : E03_33 := by
  unfold E03_33
  exact ⟨(by unfold E03_33_c1; exact @Lex.CriminalProcedure.no_limitation_not_justified), (by unfold E03_33_c2; exact @Lex.CriminalProcedure.limitation_exists), (by unfold E03_33_c3; exact @Lex.Litigation.best_is_period)⟩

def E03_34_c1 : Prop :=
  ∀ (Lim δ : ℕ) (S : ℝ), Lim < δ → Lex.CriminalProcedure.sanctionAt Lim δ S = 0

def E03_34_c2 : Prop :=
  ∀ (Lim δ : ℕ) (S g : ℝ), Lim < δ → 0 < g → Lex.CriminalProcedure.sanctionAt Lim δ S < g

def E03_34_c3 : Prop :=
  ∀ (Lim δ : ℕ) (S : ℝ), Lex.CriminalProcedure.sanctionAt (δ + Lim) δ S = S

def E03_34_c4 : Prop :=
  ∀ (h₀ T : ℕ), T ≤ h₀ → ¬∃ t, h₀ ≤ t ∧ t < T

def E03_34 : Prop :=
  E03_34_c1 ∧ E03_34_c2 ∧ E03_34_c3 ∧ E03_34_c4

theorem E03_34_holds : E03_34 := by
  unfold E03_34
  exact ⟨(by unfold E03_34_c1; exact @Lex.CriminalProcedure.escapes_of_lt), (by unfold E03_34_c2; exact @Lex.CriminalProcedure.power_undeterred), (by unfold E03_34_c3; exact @Lex.CriminalProcedure.discovery_clock), (by unfold E03_34_c4; exact @Lex.Litigation.hidden_escapes)⟩

def E03_35_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) (inst : DecidableEq E) (T : Lex.Evidence.CivilTrial C E) (inst_1 : Fintype E), (∀ l ∈ C.feasible, ∃ r, l = T.law r) → T.Symmetric → ∀ (r : Finset E), C.Justified (T.law r) ↔ ∀ (e : E), T.pV e ≠ T.pN e → (e ∈ r ↔ e ∈ T.prep)

def E03_35_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) (inst : DecidableEq E) (T : Lex.Evidence.CivilTrial C E) (inst_1 : Fintype E), T.Symmetric → ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (r : Finset E), T.gain φ r ≤ T.gain φ T.prep

def E03_35_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) (inst : DecidableEq E) (T : Lex.Evidence.CivilTrial C E) (inst_1 : Fintype E), T.Symmetric → ∀ (r : Finset E) (e : E), T.pV e ≠ T.pN e → ¬(e ∈ r ↔ e ∈ T.prep) → C.Superior (T.law T.prep) (T.law r)

def E03_35_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) (inst : DecidableEq E) (T : Lex.Evidence.CivilTrial C E), T.Symmetric → ∀ (φ : ℝ → ℝ), 0 < T.cost₁ φ → T.tOf φ = 1 / 2

def E03_35 : Prop :=
  E03_35_c1 ∧ E03_35_c2 ∧ E03_35_c3 ∧ E03_35_c4

theorem E03_35_holds : E03_35 := by
  unfold E03_35
  exact ⟨(by unfold E03_35_c1; exact @Lex.Evidence.CivilTrial.justified_iff_prep), (by unfold E03_35_c2; exact @Lex.Evidence.CivilTrial.prep_best), (by unfold E03_35_c3; exact @Lex.Evidence.CivilTrial.prep_superior), (by unfold E03_35_c4; exact @Lex.Evidence.CivilTrial.Symmetric.tOf_eq)⟩

def E03_37_c1 : Prop :=
  ∀ (E : Type) (inst : DecidableEq E) (inst_1 : Fintype E) (W₁ W₂ : Lex.World) (C₁ : Lex.Contract W₁) (C₂ : Lex.Contract W₂) (T₁ : Lex.DueProcess.Trial C₁ E) (T₂ : Lex.DueProcess.Trial C₂ E) (φ : ℝ → ℝ) (e : E), 0 < T₁.net φ e → T₂.net φ e < 0 → ∀ (r : Finset E), T₁.gain φ r < T₁.gain φ (T₁.thr φ) ∨ T₂.gain φ r < T₂.gain φ (T₂.thr φ)

def E03_37_c2 : Prop :=
  ∀ (E : Type) (inst : DecidableEq E) (inst_1 : Fintype E) (W₁ W₂ : Lex.World) (C₁ : Lex.Contract W₁) (C₂ : Lex.Contract W₂) (T₁ : Lex.DueProcess.Trial C₁ E) (T₂ : Lex.DueProcess.Trial C₂ E) (φ : ℝ → ℝ), T₁.thr φ = T₂.thr φ → ∀ (r : Finset E), T₁.gain φ r ≤ T₁.gain φ (T₁.thr φ) ∧ T₂.gain φ r ≤ T₂.gain φ (T₁.thr φ)

def E03_37_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) (inst : DecidableEq E) (inst_1 : Fintype E) (T : Lex.DueProcess.Trial C E) (E' : Type) (inst_2 : DecidableEq E') (φ : ℝ → ℝ) (g : E → E') (r' : Finset E'), ∀ᶠ (n : ℕ) in Filter.atTop, C.value n φ (T.law (Lex.Evidence.coarse g r')) ≤ C.value n φ (T.law (T.thr φ))

def E03_37_c4 : Prop :=
  ∀ (Θ : Type) (X : Type) (Y : Type) (A : Type) (inst : Fintype Θ) (inst_1 : Fintype X) (inst_2 : Fintype Y) (inst_3 : Fintype A) (inst_4 : Nonempty A) (inst_5 : DecidableEq Y) (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) (g : X → Y), Lex.Speech.value π u (Lex.Speech.garble P (Lex.Speech.det g)) ≤ Lex.Speech.value π u P

def E03_37_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) (inst : DecidableEq E) (inst_1 : Fintype E) (T : Lex.DueProcess.Trial C E) (E' : Type) (inst_2 : DecidableEq E') (φ : ℝ → ℝ) (rF : Finset E) (g : E → E') (r' : Finset E'), (∀ᶠ (n : ℕ) in Filter.atTop, C.value n φ (T.law rF) < C.value n φ (T.law (Lex.Evidence.coarse g r'))) → (∃ e, 0 < T.net φ e ∧ e ∉ rF) ∨ ∃ e, T.net φ e < 0 ∧ e ∈ rF

def E03_37_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) [inst : DecidableEq E] (T : Lex.DueProcess.Trial C E)
    (φ : ℝ → ℝ) (rF D : Finset E),
    D ⊆ rF →
      D.Nonempty →
        (∀ e ∈ D, T.net φ e < 0) → ∀ᶠ (n : ℕ) in Filter.atTop, C.value n φ (T.law rF) < C.value n φ (T.law (rF \ D))

def E03_37 : Prop :=
  E03_37_c1 ∧ E03_37_c2 ∧ E03_37_c3 ∧ E03_37_c4 ∧ E03_37_c5 ∧ E03_37_c6

theorem E03_37_holds : E03_37 := by
  unfold E03_37
  exact ⟨(by unfold E03_37_c1; exact @Lex.Evidence.hearsay_uncalibrated), (by unfold E03_37_c2; exact @Lex.Evidence.hearsay_robust), (by unfold E03_37_c3; exact @Lex.Evidence.exclusion_weak), (by unfold E03_37_c4; exact @Lex.Evidence.exclusion_is_garbling), (by unfold E03_37_c5; exact @Lex.Evidence.exclusion_helps_only_nonBayes), (by unfold E03_37_c6; exact @Lex.Evidence.prejudice_exclusion_helps)⟩

def E03_38_c1 : Prop :=
  ∀ (PG PI π : ℝ), 0 < PG → 0 < PI → 0 < π → π < 1 → ∃ α β, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ Lex.Evidence.reportPost PG PI α β = π

def E03_38_c2 : Prop :=
  ∀ (PG PI α β : ℝ), 0 < PG → 0 < PI → (PG * (1 - β) * PI ≠ PI * α * PG ↔ 1 - β ≠ α)

def E03_38_c3 : Prop :=
  ∀ (W : Lex.World) (rate : W.Being → ℝ × ℝ) (PG PI : ℝ) (x y : W.Being), rate x = rate y → Lex.Evidence.reportPost PG PI (rate x).1 (rate x).2 = Lex.Evidence.reportPost PG PI (rate y).1 (rate y).2

def E03_38_c4 : Prop :=
  ∀ (PG PI π : ℝ), 0 < PG → 0 < PI → 0 < π → π < 1 → ∃ α β, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ Lex.Evidence.reportPost PG PI α β = π

def E03_38 : Prop :=
  E03_38_c1 ∧ E03_38_c2 ∧ E03_38_c3 ∧ E03_38_c4

theorem E03_38_holds : E03_38 := by
  unfold E03_38
  exact ⟨(by unfold E03_38_c1; exact @Lex.Evidence.uncalibrated_any_posterior), (by unfold E03_38_c2; exact @Lex.Evidence.report_relevant_iff), (by unfold E03_38_c3; exact @Lex.Evidence.report_kind_blind), (by unfold E03_38_c4; exact @Lex.Adjudication.undisclosed_any_weight)⟩

def E03_39_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) (inst : DecidableEq E) (inst_1 : Fintype E) (T : Lex.DueProcess.Trial C E) (κ₁ κ₀ : ℝ), κ₁ ≤ κ₀ → LE.le (α := ℝ) (∑ e ∈ Lex.Evidence.lrRule T κ₀, T.pG e) (∑ e ∈ Lex.Evidence.lrRule T κ₁, T.pG e) ∧ LE.le (α := ℝ) (∑ e ∈ Lex.Evidence.lrRule T κ₀, T.pI e) (∑ e ∈ Lex.Evidence.lrRule T κ₁, T.pI e)

def E03_39_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) (inst : DecidableEq E) (inst_1 : Fintype E) (T : Lex.DueProcess.Trial C E) (r : Finset E), Lex.Criminal.margin T r ≤ Lex.Criminal.margin T (Lex.Evidence.lrRule T 1)

def E03_39_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) (inst : DecidableEq E) (inst_1 : Fintype E) (T : Lex.DueProcess.Trial C E) (κ₁ κ₀ : ℝ), κ₁ ≤ κ₀ → κ₀ ≤ 1 → Lex.Criminal.margin T (Lex.Evidence.lrRule T κ₁) ≤ Lex.Criminal.margin T (Lex.Evidence.lrRule T κ₀)

def E03_39_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Type) (inst : DecidableEq E) (inst_1 : Fintype E) (T : Lex.DueProcess.Trial C E) (φ : ℝ → ℝ) (δ : ℝ) (r₀ r₁ : Finset E), T.gain φ r₁ + δ * Lex.Criminal.margin T r₁ < T.gain φ r₀ + δ * Lex.Criminal.margin T r₀ ↔ T.gain φ r₁ - T.gain φ r₀ < δ * (Lex.Criminal.margin T r₀ - Lex.Criminal.margin T r₁)

def E03_39 : Prop :=
  E03_39_c1 ∧ E03_39_c2 ∧ E03_39_c3 ∧ E03_39_c4

theorem E03_39_holds : E03_39 := by
  unfold E03_39
  exact ⟨(by unfold E03_39_c1; exact @Lex.Evidence.record_raises_both), (by unfold E03_39_c2; exact @Lex.Evidence.margin_le_incriminating), (by unfold E03_39_c3; exact @Lex.Evidence.record_lowers_margin), (by unfold E03_39_c4; exact @Lex.Evidence.exclude_record_iff)⟩

def E03_40_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (V : Lex.DueProcess.Verdicts C l l'), 0 ≤ V.dConv → 0 ≤ V.dHarm → 0 < V.U → C.Superior l' l

def E03_40 : Prop :=
  E03_40_c1

theorem E03_40_holds : E03_40 := by
  unfold E03_40
  exact (by unfold E03_40_c1; exact @Lex.DueProcess.Verdicts.privilege_superior)

def E03_41_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (V : Lex.DueProcess.Verdicts C l l'), V.OffBad → V.VictimSevere → V.dI = 0 → V.dG < 0 → C.chance V.accused * V.pen < C.chance V.victim * V.harm → C.Superior l' l

def E03_41_c2 : Prop :=
  ∀ (v c κ : ℝ), 0 < κ → κ < v * c → Lex.Evidence.searchPay v 0 0 0 κ < 0 ∧ 0 < Lex.Evidence.searchPay v c 0 0 κ

def E03_41_c3 : Prop :=
  ∀ (v m κ : ℝ), κ < m → 0 < Lex.Evidence.searchPay v 0 m 0 κ

def E03_41_c4 : Prop :=
  ∀ (v c m f κ : ℝ), v * c + m - κ < f → Lex.Evidence.searchPay v c m f κ < 0

def E03_41_c5 : Prop :=
  ∀ (v c m κ : ℝ), Lex.Evidence.searchPay v c m 0 κ = v * c + m - κ

def E03_41 : Prop :=
  E03_41_c1 ∧ E03_41_c2 ∧ E03_41_c3 ∧ E03_41_c4 ∧ E03_41_c5

theorem E03_41_holds : E03_41 := by
  unfold E03_41
  exact ⟨(by unfold E03_41_c1; exact @Lex.DueProcess.Verdicts.liability_beats_exclusion), (by unfold E03_41_c2; exact @Lex.Evidence.exclusion_deters_zealous), (by unfold E03_41_c3; exact @Lex.Evidence.exclusion_fails_malicious), (by unfold E03_41_c4; exact @Lex.Evidence.liability_deters), (by unfold E03_41_c5; exact @Lex.Evidence.office_liability_fails)⟩

def E03_42_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Transfer C l l'), R.Progressive → R.levy ≤ R.relief → 0 < R.relief → C.Superior l' l

def E03_42_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → R.Lowers → (C.Prefers l' l ↔ R.burden ≤ R.gain)

def E03_42_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Transfer C l l'),
    R.Progressive → R.levy ≤ R.relief → 0 < R.relief → C.Superior l' l

def E03_42 : Prop :=
  E03_42_c1 ∧ E03_42_c2 ∧ E03_42_c3

theorem E03_42_holds : E03_42 := by
  unfold E03_42
  exact ⟨(by unfold E03_42_c1; exact @Lex.Evidence.witness_compensated), (by unfold E03_42_c2; exact @Lex.Evidence.witness_duty_iff), (by unfold E03_42_c3; exact @Lex.Courts.Transfer.superior)⟩

def E03_43_c1 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (w : ι → ℝ), (∀ i ∈ I, 0 ≤ w i) → ∀ (J Δ cp cd cs : ι → ℝ), Lex.Selection.gain I w (fun i => Lex.Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) (Lex.Litigation.suesWith J cp 0) ≤ Lex.Selection.gain I w (fun i => Lex.Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) (Lex.Selection.best fun i => Lex.Litigation.socialValue (Δ i) (cp i) (cd i) (cs i))

def E03_43_c2 : Prop :=
  ∀ (J Δ cp cd cs : ℝ), 0 < Lex.Litigation.privateGain J cp - (J + cd + cs - Δ) ↔ 0 < Lex.Litigation.socialValue Δ cp cd cs

def E03_43_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) (G : Finset W.Being) (I : Finset ι) (w : ι → ℝ) (κ : C.State → ℝ) (J Δ cp cd cs : ι → ℝ) (τ lam M : ℝ) (l l' : C.Law) (_inst : Nonempty C.State), C.Selects G I w (fun i => Lex.Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) κ l (Lex.Litigation.suesWith J cp τ) → C.Selects G I w (fun i => Lex.Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) κ l' (Lex.Selection.best fun i => Lex.Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → C.CostlyTransfers G lam → 0 ≤ lam → l' ∈ C.feasible → (∀ (s : C.State), C.lossOf G l l' s ≤ M) → Max.max (lam - 1) 0 * M < Lex.Selection.gain I w (fun i => Lex.Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) (Lex.Selection.best fun i => Lex.Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) - Lex.Selection.gain I w (fun i => Lex.Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) (Lex.Litigation.suesWith J cp τ) → ¬C.Justified l

def E03_43_c4 : Prop :=
  ∀ (J Δ cp cd cs : ℝ), Lex.Litigation.privateGain J cp - Lex.Litigation.socialValue Δ cp cd cs = J + cd + cs - Δ

def E03_43_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Transfer C l l'),
    R.Progressive → R.levy ≤ R.relief → 0 < R.relief → C.Superior l' l

def E03_43 : Prop :=
  E03_43_c1 ∧ E03_43_c2 ∧ E03_43_c3 ∧ E03_43_c4 ∧ E03_43_c5

theorem E03_43_holds : E03_43 := by
  unfold E03_43
  exact ⟨(by unfold E03_43_c1; exact @Lex.Litigation.free_court_test), (by unfold E03_43_c2; exact @Lex.Litigation.fee_aligns), (by unfold E03_43_c3; exact @Lex.Migrate.LitigationW.suit_fee_not_justified_W), (by unfold E03_43_c4; exact @Lex.Litigation.private_sub_social), (by unfold E03_43_c5; exact @Lex.Courts.Transfer.superior)⟩

def E03_44_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x t : W.Being) (k : ℝ) (dmg : C.State → ℝ) (lB lP : C.Law), Lex.Litigation.Release C x t k dmg lB lP → x ≠ t → C.chance x = C.chance t → 0 ≤ k → (∃ s, 0 < dmg s) → C.Superior lP lB

def E03_44_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x t : W.Being) (k : ℝ) (dmg : C.State → ℝ) (lB lP : C.Law), Lex.Litigation.Release C x t k dmg lB lP → x ≠ t → C.chance x = C.chance t → 0 ≤ k → (∃ s, 0 < dmg s) → lP ∈ C.feasible → ¬C.Justified lB

def E03_44_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (inst : DecidableEq W.Being) (x t : W.Being) (k : ℝ) (dmg : C.State → ℝ) (lB lP : C.Law), Lex.StatusLifts.ReleaseAny C x t k dmg lB lP → x ≠ t → C.BoundedTransfers {x, t} → (∃ s, 0 < dmg s) → lP ∈ C.feasible → ¬C.Justified lB

def E03_44 : Prop :=
  E03_44_c1 ∧ E03_44_c2 ∧ E03_44_c3

theorem E03_44_holds : E03_44 := by
  unfold E03_44
  exact ⟨(by unfold E03_44_c1; exact @Lex.Litigation.Release.superior), (by unfold E03_44_c2; exact @Lex.Litigation.Release.not_justified), (by unfold E03_44_c3; exact @Lex.StatusLifts.release_not_justified_bt)⟩

def E03_45_c1 : Prop :=
  ∀ (qp qd x cp cd f α α' : ℝ), qd ≤ qp → 0 ≤ cp + cd → α ≤ α' → Lex.Litigation.perceivedSaving qp qd x cp cd α' f ≤ Lex.Litigation.perceivedSaving qp qd x cp cd α f

def E03_45_c2 : Prop :=
  ∀ (qp qd x cp cd : ℝ), qd ≤ qp → 0 ≤ cp + cd → (qp - qd) * (x + (cp + cd)) ≤ cp + cd → (qp - qd) * x ≤ cp + cd

def E03_45_c3 : Prop :=
  ((1 : ℝ) - (0 : ℝ)) * (1 : ℝ) ≤ (3 / 2 : ℝ) ∧ ¬((1 : ℝ) - (0 : ℝ)) * ((1 : ℝ) + (3 / 2 : ℝ)) ≤ (3 / 2 : ℝ)

def E03_45_c4 : Prop :=
  ∀ (π qL qH x X cp cd : ℝ), π ≤ 1 → qL ≤ qH → x ≤ X → π * (cp + cd) < (1 - π) * (qH - qL) * x → π * (cp + cd) < (1 - π) * (qH - qL) * X

def E03_45 : Prop :=
  E03_45_c1 ∧ E03_45_c2 ∧ E03_45_c3 ∧ E03_45_c4

theorem E03_45_holds : E03_45 := by
  unfold E03_45
  exact ⟨(by unfold E03_45_c1; exact @Lex.Litigation.shifting_narrows), (by unfold E03_45_c2; exact @Lex.Litigation.english_more_trials), (by unfold E03_45_c3; exact @Lex.Litigation.english_more_trials_strict), (by unfold E03_45_c4; exact @Lex.Litigation.screen_mono)⟩

def E03_46_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (k L : ℝ) (hide : C.State → Prop) (lN lD : C.Law), Lex.Litigation.Concealment C x y k L hide lN lD → x ≠ y → C.chance x = C.chance y → 0 ≤ k → k < L → (∃ s, hide s) → C.Superior lD lN

def E03_46_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (k L : ℝ) (hide : C.State → Prop) (lN lD : C.Law), Lex.Litigation.Concealment C x y k L hide lN lD → x ≠ y → C.chance x = C.chance y → 0 ≤ k → k < L → (∃ s, hide s) → lD ∈ C.feasible → ¬C.Justified lN

def E03_46_c3 : Prop :=
  ∀ (τ : Type) (S : Finset τ) (π v : τ → ℝ),
    (∀ t ∈ S, 0 ≤ π t) →
      ∀ (r m b v₀ : ℝ),
        0 < r → (r + ∑ t ∈ S, π t) * b = r * m + ∑ t ∈ S, π t * v t → (∀ t ∈ S, v₀ ≤ v t) → v₀ < m → v₀ < b

def E03_46_c4 : Prop :=
  ∀ (τ : Type) (S : Finset τ) (π v : τ → ℝ),
    (∀ t ∈ S, 0 < π t) → ∀ (b : ℝ), ∑ t ∈ S, π t * v t = b * ∑ t ∈ S, π t → (∀ t ∈ S, v t ≤ b) → ∀ t ∈ S, v t = b

def E03_46 : Prop :=
  E03_46_c1 ∧ E03_46_c2 ∧ E03_46_c3 ∧ E03_46_c4

theorem E03_46_holds : E03_46 := by
  unfold E03_46
  exact ⟨(by unfold E03_46_c1; exact @Lex.Litigation.Concealment.superior), (by unfold E03_46_c2; exact @Lex.Litigation.Concealment.not_justified), (by unfold E03_46_c3; exact @Lex.Litigation.below_belief), (by unfold E03_46_c4; exact @Lex.Litigation.unravel)⟩

def E03_47_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (cr co : ℝ) (lN lP : C.Law), C.Abuse x y cr co lN lP → W.actor x → 0 ≤ cr → 0 < co → lP ∈ C.feasible → ¬C.Justified lN

def E03_47_c2 : Prop :=
  ∀ (cr m : ℝ), cr < m → 0 < 0 - cr + m

def E03_47_c3 : Prop :=
  ∀ (v cr co τ : ℝ), 0 ≤ τ → 0 ≤ co → cr + co < v → cr + Lex.Litigation.shifted co τ < v

def E03_47_c4 : Prop :=
  ∀ (co τ : ℝ), co - Lex.Litigation.shifted co τ ≤ τ

def E03_47 : Prop :=
  E03_47_c1 ∧ E03_47_c2 ∧ E03_47_c3 ∧ E03_47_c4

theorem E03_47_holds : E03_47 := by
  unfold E03_47
  exact ⟨(by unfold E03_47_c1; exact @Lex.Litigation.discovery_not_justified), (by unfold E03_47_c2; exact @Lex.Litigation.abusive_request), (by unfold E03_47_c3; exact @Lex.Litigation.threshold_keeps), (by unfold E03_47_c4; exact @Lex.Litigation.threshold_bounds)⟩

def E03_48_c1 : Prop :=
  ∀ (φ q h cj : ℝ), (1 - φ) * q * h < cj → (1 - φ) * q * h - cj < 0

def E03_48_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) (G : Finset W.Being) (I : Finset ι) (w v : ι → ℝ) (κ : C.State → ℝ) (lI lA : C.Law) (lam M : ℝ) (_inst : Nonempty C.State), (C.Selects G I w v κ lI fun x => Bool.false) → C.Selects G I w v κ lA (Lex.Selection.best v) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lI s b ≤ C.welfare lA s b) → C.CostlyTransfers G lam → 0 ≤ lam → lA ∈ C.feasible → (∀ (s : C.State), C.lossOf G lI lA s ≤ M) → (Max.max (lam - 1) 0 * M < Lex.Selection.gain I w v (Lex.Selection.best v) - Lex.Selection.gain I w v fun x => Bool.false) → ¬C.Justified lI

def E03_48_c3 : Prop :=
  ∀ (n : ℕ) (q h F k : ℝ), k < q * h → F / (q * h - k) < ↑n → F + k * ↑n < q * h * ↑n

def E03_48_c4 : Prop :=
  ∀ (n : ℕ) (q h c : ℝ), q * h ≤ c → (↑n * if c < q * h then q * h else 0) = 0

def E03_48_c5 : Prop :=
  ∀ (φ R S δ : ℝ), φ ≤ 1 → R - δ ≤ S → (1 - φ) * R - (1 - φ) * S ≤ (1 - φ) * δ

def E03_48 : Prop :=
  E03_48_c1 ∧ E03_48_c2 ∧ E03_48_c3 ∧ E03_48_c4 ∧ E03_48_c5

theorem E03_48_holds : E03_48 := by
  unfold E03_48
  exact ⟨(by unfold E03_48_c1; exact @Lex.Litigation.opt_in_fails), (by unfold E03_48_c2; exact @Lex.Migrate.LitigationW.collective_required_W), (by unfold E03_48_c3; exact @Lex.Litigation.aggregate_brought), (by unfold E03_48_c4; exact @Lex.Litigation.negative_value_liability), (by unfold E03_48_c5; exact @Lex.Litigation.approval_bound)⟩

def E03_49_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) (G : Finset W.Being) (I : Finset ι) (w v : ι → ℝ) (κ : C.State → ℝ) (lB lC : C.Law) (lam M : ℝ) (_inst : Nonempty C.State), (C.Selects G I w v κ lB fun x => Bool.false) → C.Selects G I w v κ lC (Lex.Selection.best v) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lB s b ≤ C.welfare lC s b) → C.CostlyTransfers G lam → 0 ≤ lam → lC ∈ C.feasible → (∀ (s : C.State), C.lossOf G lB lC s ≤ M) → (Max.max (lam - 1) 0 * M < Lex.Selection.gain I w v (Lex.Selection.best v) - Lex.Selection.gain I w v fun x => Bool.false) → ¬C.Justified lB

def E03_49_c2 : Prop :=
  ∀ (q x c : ℝ), 0 < c → c < q * x → 0 < c / (q * x) ∧ c / (q * x) < 1 ∧ c / (q * x) * (q * x) = c ∧ (1 - c / (q * x)) * (q * x) = q * x - c

def E03_49_c3 : Prop :=
  ∀ (φ q x c : ℝ), 0 < φ * x → c ≤ φ * (q * x) → c / (φ * x) ≤ q

def E03_49_c4 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (q x c f : ℝ), 0 < q → q ≤ 1 → 0 ≤ c → c ≤ q * x → f * (q * x) = c → q * φ (x - c) + (1 - q) * φ (-c) ≤ q * φ ((1 - f) * x) + (1 - q) * φ 0

def E03_49_c5 : Prop :=
  ∀ (φ R K S : ℝ), 0 < φ → φ ≤ 1 → φ * R - K < φ * S → (1 - φ) * (R - S) ≤ (1 - φ) * (K / φ)

def E03_49_c6 : Prop :=
  ∀ (q x c f : ℝ),
    0 < q →
      q < 1 →
        0 < c →
          c ≤ q * x →
            f * (q * x) = c →
              ∃ φ, Lex.Chooser φ ∧ q * φ (x - c) + (1 - q) * φ (-c) < q * φ ((1 - f) * x) + (1 - q) * φ 0

def E03_49 : Prop :=
  E03_49_c1 ∧ E03_49_c2 ∧ E03_49_c3 ∧ E03_49_c4 ∧ E03_49_c5 ∧ E03_49_c6

theorem E03_49_holds : E03_49 := by
  unfold E03_49
  exact ⟨(by unfold E03_49_c1; exact @Lex.Migrate.LitigationW.ban_not_justified_W), (by unfold E03_49_c2; exact @Lex.Litigation.contingency_finances), (by unfold E03_49_c3; exact @Lex.Litigation.contingency_screens), (by unfold E03_49_c4; exact @Lex.Litigation.contingency_insures), (by unfold E03_49_c5; exact @Lex.Litigation.contingency_agency_bound), (by unfold E03_49_c6; exact @Lex.Profession.contingency_strict)⟩

def E03_50_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (g h : ℝ) (lA lT : C.Law), Lex.Contracts.ExploitativeTerm C x y g h lA lT → x ≠ y → C.chance x = C.chance y → 0 ≤ g → g < h → W.actor x → lT ∈ C.feasible → ¬C.Justified lA

def E03_50_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (y : W.Being) (L : ℝ) (err : C.State → Prop) (inst : DecidablePred err) (lR lL : C.Law), C.WrongedOnly y L err lR lL → 0 < L → (∃ s, err s) → lL ∈ C.feasible → ¬C.Justified lR

def E03_50_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (z : W.Being), W.actor z → C.selfish s z → ∀ (merits favour : C.Action) (fee R : ℝ), C.payoffIf l s z merits = fee → C.payoffIf l s z favour = fee + R → 0 < R → C.act l s z ≠ merits

def E03_50_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (g h : ℝ) (lA lT : C.Law), Lex.Contracts.ExploitativeTerm C x y g h lA lT → x ≠ y → C.chance x = C.chance y → 0 ≤ g → g < h → W.actor x → lT ∈ C.feasible → ¬C.Justified lA

def E03_50 : Prop :=
  E03_50_c1 ∧ E03_50_c2 ∧ E03_50_c3 ∧ E03_50_c4

theorem E03_50_holds : E03_50 := by
  unfold E03_50
  exact ⟨(by unfold E03_50_c1; exact @Lex.Litigation.unread_clause_not_justified), (by unfold E03_50_c2; exact @Lex.Litigation.repeatPlayer_not_justified), (by unfold E03_50_c3; exact @Lex.Litigation.selfish_arbitrator_favours), (by unfold E03_50_c4; exact @Lex.Contracts.ExploitativeTerm.not_justified)⟩

def E03_51_c1 : Prop :=
  ∀ (p Hp Hd : ℝ), 0 < Hp + Hd → (Lex.Remedies.errGrant p Hd < Lex.Remedies.errDeny p Hp ↔ Hd / (Hp + Hd) < p)

def E03_51_c2 : Prop :=
  ∀ (p Hp Hd : ℝ) (grant : Bool), Lex.Remedies.lpErr p Hp Hd ≤ if grant = Bool.true then Lex.Remedies.errGrant p Hd else Lex.Remedies.errDeny p Hp

def E03_51_c3 : Prop :=
  ∀ (p Hd : ℝ), p < 1 → 0 < Hd → Lex.Remedies.errDeny p 0 < Lex.Remedies.errGrant p Hd

def E03_51_c4 : Prop :=
  (1 / 3 : ℝ) < (1 / 2 : ℝ) ∧ Lex.Remedies.errGrant (1 / 3 : ℝ) (1 : ℝ) < Lex.Remedies.errDeny (1 / 3 : ℝ) (3 : ℝ)

def E03_51_c5 : Prop :=
  (1 / 2 : ℝ) < (2 / 3 : ℝ) ∧
    (0 : ℝ) < (1 : ℝ) ∧ Lex.Remedies.errDeny (2 / 3 : ℝ) (1 : ℝ) < Lex.Remedies.errGrant (2 / 3 : ℝ) (3 : ℝ)

def E03_51_c6 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (p Hp Hd : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ Hd → Hd ≤ Hp → Lex.Remedies.errGrant p Hd ≤ Lex.Remedies.errDeny p Hp → p * φ (-Hp) + (1 - p) * φ 0 + φ 0 ≤ φ 0 + ((1 - p) * φ (-Hd) + p * φ 0)

def E03_51_c7 : Prop :=
  Lex.BadMinority Lex.Remedies.M.lowP ∧ Lex.Remedies.M.lowP.Superior Bool.true Bool.false ∧ Lex.Remedies.M.lowP.Justified Bool.true ∧ ¬Lex.Remedies.M.lowP.Justified Bool.false

def E03_51_c8 : Prop :=
  Lex.Remedies.errGrant (2 / 3) (3 / 2) < Lex.Remedies.errDeny (2 / 3) 1 ∧ Lex.Remedies.splitφ 0 + ((1 - 2 / 3) * Lex.Remedies.splitφ (-(3 / 2)) + 2 / 3 * Lex.Remedies.splitφ 0) < 2 / 3 * Lex.Remedies.splitφ (-1) + (1 - 2 / 3) * Lex.Remedies.splitφ 0 + Lex.Remedies.splitφ 0

def E03_51 : Prop :=
  E03_51_c1 ∧ E03_51_c2 ∧ E03_51_c3 ∧ E03_51_c4 ∧ E03_51_c5 ∧ E03_51_c6 ∧ E03_51_c7 ∧ E03_51_c8

theorem E03_51_holds : E03_51 := by
  unfold E03_51
  exact ⟨(by unfold E03_51_c1; exact @Lex.Remedies.lp_threshold_iff), (by unfold E03_51_c2; exact @Lex.Remedies.lpErr_le), (by unfold E03_51_c3; exact @Lex.Remedies.reparable_deny), (by unfold E03_51_c4; exact @Lex.Remedies.likelihood_rule_errs), (by unfold E03_51_c5; exact @Lex.Remedies.likely_rule_errs), (by unfold E03_51_c6; exact @Lex.Remedies.lp_every_chooser), (by unfold E03_51_c7; exact @Lex.Remedies.M.lowP_grant), (by unfold E03_51_c8; exact @Lex.Remedies.lp_split)⟩

def E03_52_c1 : Prop :=
  ∀ (p Hp Hd c : ℝ), Lex.Remedies.privateNet p Hp c Hd = Lex.Remedies.socialNet p Hp Hd c

def E03_52_c2 : Prop :=
  ∀ (p Hp Hd L : ℝ), p < 1 → L < Hd → ∃ c, 0 < Lex.Remedies.privateNet p Hp c L ∧ Lex.Remedies.socialNet p Hp Hd c < 0

def E03_52_c3 : Prop :=
  ∀ (A Hd : ℝ), Min.min Hd (A + Max.max 0 (Hd - A)) = Hd ∧ ∀ (S : ℝ), 0 ≤ S → Min.min Hd (A + S) = Hd → Max.max 0 (Hd - A) ≤ S

def E03_52_c4 : Prop :=
  Lex.BadMinority Lex.Remedies.M.bond ∧ Lex.Remedies.Burdens Lex.Remedies.M.bond Bool.true Bool.false ∧ Lex.Remedies.M.bond.Superior Bool.true Bool.false ∧ Lex.Remedies.M.bond.Justified Bool.true ∧ ¬Lex.Remedies.M.bond.Justified Bool.false

def E03_52 : Prop :=
  E03_52_c1 ∧ E03_52_c2 ∧ E03_52_c3 ∧ E03_52_c4

theorem E03_52_holds : E03_52 := by
  unfold E03_52
  exact ⟨(by unfold E03_52_c1; exact @Lex.Remedies.full_liability_aligns), (by unfold E03_52_c2; exact @Lex.Remedies.undercap_overapplies), (by unfold E03_52_c3; exact @Lex.Remedies.least_security), (by unfold E03_52_c4; exact @Lex.Remedies.M.bond_superior)⟩

def E03_53_c1 : Prop :=
  ∀ (F ℓ : ℝ), 0 < F - ℓ ↔ ℓ < F

def E03_53_c2 : Prop :=
  ∀ (q g ℓ : ℝ), 0 < q → q < 1 → 0 < ℓ → ℓ ≤ g → ℓ < g / q

def E03_53_c3 : Prop :=
  ∀ (ℓ : ℝ), 0 ≤ ℓ → ∀ (uc un F : ℝ), uc - (un - F) = uc - (un - F) ∧ -ℓ ≤ 0

def E03_53 : Prop :=
  E03_53_c1 ∧ E03_53_c2 ∧ E03_53_c3

theorem E03_53_holds : E03_53 := by
  unfold E03_53
  exact ⟨(by unfold E03_53_c1; exact @Lex.Remedies.payee_creditor_iff), (by unfold E03_53_c2; exact @Lex.Remedies.astreinte_obstructs), (by unfold E03_53_c3; exact @Lex.Remedies.payee_neutral)⟩

def E03_54_c1 : Prop :=
  ∀ (π₀ ρ V D : ℝ), 0 ≤ π₀ → π₀ < 1 → 0 < ρ → ρ ≤ 1 → 0 ≤ V → 0 < D → ∃ T, ∀ (t : ℕ), T ≤ t → Lex.Remedies.post π₀ ρ t * ρ * V < D

def E03_54_c2 : Prop :=
  ∀ (π₀ ρ : ℝ), 0 ≤ π₀ → π₀ < 1 → ρ ≤ 1 → ∀ (t : ℕ), Lex.Remedies.post π₀ ρ t ≤ π₀ * (1 - ρ) ^ t / (1 - π₀)

def E03_54_c3 : Prop :=
  ∀ (π₀ V D : ℝ), 0 < D → ∀ (t : ℕ), Lex.Remedies.post π₀ 0 t * 0 * V - D < 0

def E03_54_c4 : Prop :=
  Lex.BadMinority Lex.Remedies.M.cap ∧ Lex.Remedies.Burdens Lex.Remedies.M.cap Bool.true Bool.false ∧ Lex.Remedies.M.cap.Justified Bool.true ∧ ¬Lex.Remedies.M.cap.Justified Bool.false

def E03_54_c5 : Prop :=
  ∀ (q A g : ℝ), 0 ≤ q → ((∀ (f : ℝ), ¬g ≤ q * Min.min f A) ↔ q * A < g)

def E03_54 : Prop :=
  E03_54_c1 ∧ E03_54_c2 ∧ E03_54_c3 ∧ E03_54_c4 ∧ E03_54_c5

theorem E03_54_holds : E03_54 := by
  unfold E03_54
  exact ⟨(by unfold E03_54_c1; exact @Lex.Remedies.coercion_ends), (by unfold E03_54_c2; exact @Lex.Remedies.post_le), (by unfold E03_54_c3; exact @Lex.Remedies.inability_never), (by unfold E03_54_c4; exact @Lex.Remedies.M.cap_superior), (by unfold E03_54_c5; exact @Lex.Remedies.fine_fails_iff)⟩

def E03_55_c1 : Prop :=
  Lex.BadMinority Lex.Remedies.M.cap2 ∧ Lex.Remedies.M.cap2.Superior Bool.false Bool.true ∧ Lex.Remedies.M.cap2.Justified Bool.false ∧ ¬Lex.Remedies.M.cap2.Justified Bool.true

def E03_55_c2 : Prop :=
  ∀ (q A g : ℝ), 0 ≤ q → ((∀ (f : ℝ), ¬g ≤ q * Min.min f A) ↔ q * A < g)

def E03_55_c3 : Prop :=
  ∀ (π₀ V D : ℝ), 0 < D → ∀ (t : ℕ), Lex.Remedies.post π₀ 0 t * 0 * V - D < 0

def E03_55 : Prop :=
  E03_55_c1 ∧ E03_55_c2 ∧ E03_55_c3

theorem E03_55_holds : E03_55 := by
  unfold E03_55
  exact ⟨(by unfold E03_55_c1; exact @Lex.Remedies.M.cap_needed), (by unfold E03_55_c2; exact @Lex.Remedies.fine_fails_iff), (by unfold E03_55_c3; exact @Lex.Remedies.inability_never)⟩

def E03_56_c1 : Prop :=
  ∀ (uc un s : ℝ), uc - s - (un - s) = uc - un

def E03_56_c2 : Prop :=
  ∀ (uc un s : ℝ), un - s ≤ uc ↔ un - uc ≤ s

def E03_56_c3 : Prop :=
  ∀ (a : Lex.CriminalGeneral.Act) (malice : Prop), a.Listed malice ↔ (malice ∨ a.g ≤ a.π * a.h) ∧ (a.p * a.π * a.h < a.g ∨ a.p * a.π * a.A < a.g)

def E03_56 : Prop :=
  E03_56_c1 ∧ E03_56_c2 ∧ E03_56_c3

theorem E03_56_holds : E03_56 := by
  unfold E03_56
  exact ⟨(by unfold E03_56_c1; exact @Lex.Remedies.nonPurgeable_neutral), (by unfold E03_56_c2; exact @Lex.Remedies.purgeable_coerces), (by unfold E03_56_c3; exact @Lex.CriminalGeneral.Act.listed_iff)⟩

def E03_57_c1 : Prop :=
  ∀ (q x y : ℝ), 0 ≤ q → q ≤ 1 → 0 ≤ Lex.Remedies.declValue q x y

def E03_57_c2 : Prop :=
  ∀ (q x y : ℝ), 0 < q → q < 1 → 0 < x → y < 0 → 0 < Lex.Remedies.declValue q x y

def E03_57_c3 : Prop :=
  ∀ (x y : ℝ), Lex.Remedies.declValue 1 x y = 0 ∧ Lex.Remedies.declValue 0 x y = 0

def E03_57 : Prop :=
  E03_57_c1 ∧ E03_57_c2 ∧ E03_57_c3

theorem E03_57_holds : E03_57 := by
  unfold E03_57
  exact ⟨(by unfold E03_57_c1; exact @Lex.Remedies.declValue_nonneg), (by unfold E03_57_c2; exact @Lex.Remedies.declValue_pos), (by unfold E03_57_c3; exact @Lex.Remedies.declValue_certain)⟩

def E03_58_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (c v : W.Being) (lA lE : C.Law), Lex.Profession.FutureHarm C c v lA lE → C.ParetoBetter lE lA

def E03_58_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (c v : W.Being) (lA lE : C.Law), Lex.Profession.FutureHarm C c v lA lE → C.Superior lE lA

def E03_58_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (c v : W.Being) (lA lE : C.Law), Lex.Profession.FutureHarm C c v lA lE → lE ∈ C.feasible → ¬C.Justified lA

def E03_58_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (k : W.Being), W.actor k → C.selfish s k → ∀ (disclose silent : C.Action), C.payoffIf l s k disclose < C.payoffIf l s k silent → C.act l s k ≠ disclose

def E03_58_c5 : Prop :=
  ∀ (k q S : ℝ), -(q * S) ≤ -k ↔ k ≤ q * S

def E03_58 : Prop :=
  E03_58_c1 ∧ E03_58_c2 ∧ E03_58_c3 ∧ E03_58_c4 ∧ E03_58_c5

theorem E03_58_holds : E03_58 := by
  unfold E03_58
  exact ⟨(by unfold E03_58_c1; exact @Lex.Profession.FutureHarm.paretoBetter), (by unfold E03_58_c2; exact @Lex.Profession.FutureHarm.superior), (by unfold E03_58_c3; exact @Lex.Profession.FutureHarm.not_justified), (by unfold E03_58_c4; exact @Lex.Profession.selfish_counsel_silent), (by unfold E03_58_c5; exact @Lex.Profession.duty_discloses_iff)⟩

def E03_59_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lR lC : C.Law), Lex.Administration.Informed C lR lC → lC ∈ C.feasible → ¬C.Justified lR

def E03_59_c2 : Prop :=
  ∀ (a b c : ℝ), 0 < b → c < a → a - b * ((a - c) / (2 * b)) = (a + c) / 2 ∧ c < (a + c) / 2

def E03_59_c3 : Prop :=
  Lex.Worlds.Kinds.worldK.kind 1 = Lex.Kind.ai ∧ Lex.Administration.Informed Lex.Profession.Models.cAP Bool.false Bool.true ∧ ¬Lex.Profession.Models.cAP.Justified Bool.false ∧ Lex.Profession.Models.cAP.Justified Bool.true ∧ Lex.BadMinority Lex.Profession.Models.cAP

def E03_59_c4 : Prop :=
  ∀ (sH sL h : ℝ), sL - h < Max.max sH 0 ↔ sL - Max.max sH 0 < h

def E03_59 : Prop :=
  E03_59_c1 ∧ E03_59_c2 ∧ E03_59_c3 ∧ E03_59_c4

theorem E03_59_holds : E03_59 := by
  unfold E03_59
  exact ⟨(by unfold E03_59_c1; exact @Lex.Profession.reserve_not_justified), (by unfold E03_59_c2; exact @Lex.Profession.reserve_price), (by unfold E03_59_c3; exact @Lex.Profession.Models.ai_provider_model), (by unfold E03_59_c4; exact @Lex.Administration.licensing_better_iff_harm)⟩

def E03_60_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (cl : W.Being) (lB lO : C.Law), Lex.Profession.OwnerLiability C cl lB lO → C.Superior lO lB

def E03_60_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (cl : W.Being) (lB lO : C.Law), Lex.Profession.OwnerLiability C cl lB lO → lO ∈ C.feasible → ¬C.Justified lB

def E03_60_c3 : Prop :=
  Lex.Profession.OwnerLiability Lex.Profession.Models.cOW 0 Bool.false Bool.true ∧ ¬Lex.Profession.Models.cOW.Justified Bool.false ∧ Lex.Profession.Models.cOW.Justified Bool.true ∧ Lex.BadMinority Lex.Profession.Models.cOW

def E03_60 : Prop :=
  E03_60_c1 ∧ E03_60_c2 ∧ E03_60_c3

theorem E03_60_holds : E03_60 := by
  unfold E03_60
  exact ⟨(by unfold E03_60_c1; exact @Lex.Profession.OwnerLiability.superior), (by unfold E03_60_c2; exact @Lex.Profession.OwnerLiability.ban_not_justified), (by unfold E03_60_c3; exact @Lex.Profession.Models.ownership_model)⟩

def E03_61_c1 : Prop :=
  ∀ (a b c : ℝ), 0 < b → c < a → a - b * ((a - c) / (2 * b)) = (a + c) / 2 ∧ c < (a + c) / 2

def E03_61_c2 : Prop :=
  ∀ (a b c : ℝ), 0 < b → c < a → (∀ (q : ℝ), (a - b * q - c) * q ≤ (a - b * ((a - c) / (2 * b)) - c) * ((a - c) / (2 * b))) ∧ (a - c) / (2 * b) < (a - c) / b ∧ 0 < (a - c) ^ 2 / (8 * b)

def E03_61 : Prop :=
  E03_61_c1 ∧ E03_61_c2

theorem E03_61_holds : E03_61 := by
  unfold E03_61
  exact ⟨(by unfold E03_61_c1; exact @Lex.Profession.reserve_price), (by unfold E03_61_c2; exact @Lex.Administration.board_restricts)⟩

open scoped Classical in

def E03_62_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lP : C.Law) (G : Finset W.Being) (x : W.Being) (κ : ℝ),
    W.actor x →
      0 < κ →
        G.Nonempty →
          lA ∈ C.feasible →
            (∀ (s : C.State), ∀ b ∈ G, C.welfare lP s b = C.welfare lA s b - if C.bad s x then κ else 0) →
              (∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lA s b) → ¬C.Justified lP

def E03_62_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (x : W.Being), W.actor x → C.selfish s x → ¬C.bad s x → ∀ (sue stay : C.Action) (a cf : ℝ), C.payoffIf l s x sue = a - cf + C.malice l s x → C.payoffIf l s x stay = a → 0 < cf → C.act l s x ≠ sue

def E03_62_c3 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal), Lex.BadMinority (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.Two3.M (Lex.Administration.Models.wST 0)) ∧ Lex.Contract.Justified (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.Two3.M (Lex.Administration.Models.wST 0)) Bool.true ∧ ¬Lex.Contract.Justified (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.Two3.M (Lex.Administration.Models.wST 0)) Bool.false

def E03_62_c4 : Prop :=
  ∀ (n : ℕ) (q h F k : ℝ), k < q * h → F / (q * h - k) < ↑n → F + k * ↑n < q * h * ↑n

def E03_62_c5 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal), Lex.BadMinority (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.Two3.M (Lex.Administration.Models.wST 2)) ∧ Lex.Contract.Justified (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.Two3.M (Lex.Administration.Models.wST 2)) Bool.false

def E03_62 : Prop :=
  E03_62_c1 ∧ E03_62_c2 ∧ E03_62_c3 ∧ E03_62_c4 ∧ E03_62_c5

theorem E03_62_holds : E03_62 := by
  unfold E03_62
  exact ⟨(by unfold E03_62_c1; exact @Lex.Administration.popular_standing_not_justified), (by unfold E03_62_c2; exact @Lex.Administration.unaffected_good_no_suit), (by unfold E03_62_c3; exact @Lex.Administration.Models.standing_model), (by unfold E03_62_c4; exact @Lex.Administration.association_sues), (by unfold E03_62_c5; exact @Lex.Administration.Models.standing_needed)⟩

def E03_63_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e r e' : ℝ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.Courts.errAfter e r e' 0 * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.Courts.errAfter e r e' 1 * case b) → 0 ≤ e * r - (1 - e) * e' → R.burden < (e * r - (1 - e) * e') * R.stake case → l' ∈ C.feasible → ¬C.Justified l

def E03_63_c2 : Prop :=
  ∀ (e x : ℝ), 0 < x → (Lex.Courts.errAfter e x x 1 < Lex.Courts.errAfter e x x 0 ↔ 1 / 2 < e)

def E03_63_c3 : Prop :=
  ∀ (e x : ℝ), 0 < x → e < 1 / 2 → Lex.Courts.errAfter e x x 0 < Lex.Courts.errAfter e x x 1

def E03_63_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l') (case : W.Being → ℝ) (e x : ℝ), 0 < x → e < 1 / 2 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.Courts.errAfter e x x 0 * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.Courts.errAfter e x x 1 * case b) → 0 < R.stake case → ¬C.Superior l' l

def E03_63 : Prop :=
  E03_63_c1 ∧ E03_63_c2 ∧ E03_63_c3 ∧ E03_63_c4

theorem E03_63_holds : E03_63 := by
  unfold E03_63
  exact ⟨(by unfold E03_63_c1; exact @Lex.FederalCourts.exemption_not_justified), (by unfold E03_63_c2; exact @Lex.FederalCourts.standardless_lowers_iff), (by unfold E03_63_c3; exact @Lex.FederalCourts.standardless_raises), (by unfold E03_63_c4; exact @Lex.FederalCourts.standardless_not_superior)⟩

def E03_64_c1 : Prop :=
  ∀ (eA eC H v h D : ℝ), eA * H < eC * H + v * h * D ↔ (eA - eC) * H < v * h * D

def E03_64_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (eA eC w : ℝ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = (eC + w) * case b ∧ Lex.Courts.mass C R.wrong' b = eA * case b) → eA ≤ eC + w → R.burden < (eC + w - eA) * R.stake case → C.Superior l' l

def E03_64_c3 : Prop :=
  ∀ (eA eC H : ℝ), eC < eA → 0 < H → eC * H + 0 < eA * H

def E03_64 : Prop :=
  E03_64_c1 ∧ E03_64_c2 ∧ E03_64_c3

theorem E03_64_holds : E03_64 := by
  unfold E03_64
  exact ⟨(by unfold E03_64_c1; exact @Lex.FederalCourts.advisory_better_iff), (by unfold E03_64_c2; exact @Lex.FederalCourts.abstract_review_superior), (by unfold E03_64_c3; exact @Lex.FederalCourts.advisory_worse_without_delay)⟩

def E03_65_c1 : Prop :=
  ∀ (p β q r : ℝ), p * β - Lex.FederalCourts.collateralRate p β q r = p * β * (1 - q) * r

def E03_65_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (p β q r : ℝ), 0 ≤ p → 0 ≤ β → q ≤ 1 → 0 ≤ r → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = p * β * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.FederalCourts.collateralRate p β q r * case b) → R.burden < p * β * (1 - q) * r * R.stake case → C.Superior l' l

def E03_65 : Prop :=
  E03_65_c1 ∧ E03_65_c2

theorem E03_65_holds : E03_65 := by
  unfold E03_65
  exact ⟨(by unfold E03_65_c1; exact @Lex.FederalCourts.collateral_gap), (by unfold E03_65_c2; exact @Lex.FederalCourts.collateral_superior)⟩

def E03_66_c1 : Prop :=
  ∀ (p β eA eC : ℝ), p < 1 → 0 < β → eC ≤ eA → eA < 1 → Lex.Courts.finalErr p eC < Lex.Courts.finalErr (p + (1 - p) * β) eA

def E03_66_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lN : C.Law) (R : Lex.Courts.Reform C lD lN), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (pA eA pC eC : ℝ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.Courts.finalErr pA eA * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.Courts.finalErr pC eC * case b) → Lex.Courts.finalErr pC eC ≤ Lex.Courts.finalErr pA eA → R.burden < (Lex.Courts.finalErr pA eA - Lex.Courts.finalErr pC eC) * R.stake case → C.Superior lN lD

def E03_66_c3 : Prop :=
  Lex.BadMinority
      (Lex.ThreeActors.Courts3.CD (1 / 8)
        (by norm_num)
        Set.univ) ∧
    (Lex.ThreeActors.Courts3.CD (1 / 8)
          (by norm_num)
          Set.univ).Superior
      1 0

def E03_66_c4 : Prop :=
  ∀ (p β e : ℝ), Lex.Courts.finalErr (p + (1 - p) * β) e = Lex.Courts.finalErr p (β + (1 - β) * e)

def E03_66 : Prop :=
  E03_66_c1 ∧ E03_66_c2 ∧ E03_66_c3 ∧ E03_66_c4

theorem E03_66_holds : E03_66 := by
  unfold E03_66
  exact ⟨(by unfold E03_66_c1; exact @Lex.Administration.own_power_de_novo), (by unfold E03_66_c2; exact @Lex.Administration.de_novo_superior), (by unfold E03_66_c3; exact @Lex.Administration.Models.reform_models), (by unfold E03_66_c4; exact @Lex.Courts.capture_eq)⟩

def E03_67_c1 : Prop :=
  ∀ (pA eA pC eC : ℝ), pA ≤ pC → eA ≤ eC → eC ≤ 1 → pC ≤ 1 → Lex.Courts.finalErr pA eA ≤ Lex.Courts.finalErr pC eC

def E03_67_c2 : Prop :=
  ∀ (pA eA pC eC : ℝ), pC ≤ pA → eA ≤ 1 → pA ≤ 1 → Lex.Courts.finalErr pA eA < Lex.Courts.finalErr pC eC → eA < eC

def E03_67_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lN : C.Law) (R : Lex.Courts.Reform C lD lN), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (pA eA pC eC : ℝ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.Courts.finalErr pA eA * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.Courts.finalErr pC eC * case b) → Lex.Courts.finalErr pC eC ≤ Lex.Courts.finalErr pA eA → R.burden < (Lex.Courts.finalErr pA eA - Lex.Courts.finalErr pC eC) * R.stake case → C.Superior lN lD

def E03_67_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lD lN : C.Law) (R : Lex.Courts.Reform C lD lN) (case : W.Being → ℝ) (pA eA pC eC : ℝ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.Courts.finalErr pA eA * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.Courts.finalErr pC eC * case b) → (Lex.Courts.finalErr pA eA - Lex.Courts.finalErr pC eC) * R.stake case < R.burden → ¬C.Superior lN lD

def E03_67 : Prop :=
  E03_67_c1 ∧ E03_67_c2 ∧ E03_67_c3 ∧ E03_67_c4

theorem E03_67_holds : E03_67 := by
  unfold E03_67
  exact ⟨(by unfold E03_67_c1; exact @Lex.Administration.deference_of_le), (by unfold E03_67_c2; exact @Lex.Administration.deference_needs_expertise), (by unfold E03_67_c3; exact @Lex.Administration.de_novo_superior), (by unfold E03_67_c4; exact @Lex.Administration.deference_kept)⟩

def E03_68_c1 : Prop :=
  ∀ (p β e : ℝ), p < 1 → 0 < β → e < 1 → Lex.Courts.finalErr p e < Lex.Courts.finalErr (p + (1 - p) * β) e

def E03_68_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (R : Lex.Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ), (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (p β e : ℝ), p < 1 → 0 < β → e < 1 → (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = Lex.Courts.finalErr (p + (1 - p) * β) e * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.Courts.finalErr p e * case b) → R.burden < (Lex.Courts.finalErr (p + (1 - p) * β) e - Lex.Courts.finalErr p e) * R.stake case → C.Superior l' l

def E03_68_c3 : Prop :=
  (Lex.ThreeActors.Courts3.CD (1 / 8) (by norm_num) Set.univ).Superior 1 0

def E03_68_c4 : Prop :=
  ∀ (p β eA eC : ℝ), p < 1 → 0 < β → eC ≤ eA → eA < 1 → Lex.Courts.finalErr p eC < Lex.Courts.finalErr (p + (1 - p) * β) eA

def E03_68_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (o : W.Being), W.actor o → C.selfish s o → ∀ (merits forParty : C.Action), C.payoffIf l s o merits < C.payoffIf l s o forParty → C.act l s o ≠ merits

def E03_68_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (j : W.Being), W.actor j → C.selfish s j → ∀ (merits : C.Action), (∀ (a : C.Action), a ≠ merits → C.payoffIf l s j a < C.payoffIf l s j merits) → C.act l s j = merits

def E03_68 : Prop :=
  E03_68_c1 ∧ E03_68_c2 ∧ E03_68_c3 ∧ E03_68_c4 ∧ E03_68_c5 ∧ E03_68_c6

theorem E03_68_holds : E03_68 := by
  unfold E03_68
  exact ⟨(by unfold E03_68_c1; exact @Lex.Regulation.separation_lowers_error), (by unfold E03_68_c2; exact @Lex.Regulation.separation_superior), (by unfold E03_68_c3; exact @Lex.Regulation.Models.separation_model), (by unfold E03_68_c4; exact @Lex.Administration.own_power_de_novo), (by unfold E03_68_c5; exact @Lex.Administration.dependent_official), (by unfold E03_68_c6; exact @Lex.Courts.merits_of_insulated)⟩

def E03_69_c1 : Prop :=
  ∀ (pS H cL cS δ : ℝ), 0 < cL + δ → Lex.HumanRights.directLoss pS H cS < Lex.Regulation.exhaustDelayLoss 1 pS H cL cS δ

def E03_69_c2 : Prop :=
  ∀ (qL pS H cL cS δ : ℝ), Lex.Regulation.exhaustDelayLoss qL pS H cL cS δ ≤ Lex.HumanRights.directLoss pS H cS ↔ cL + δ ≤ (1 - qL) * (pS * H + cS)

def E03_69_c3 : Prop :=
  ∀ (qL pS H cL cS δ : ℝ), 0 ≤ qL → 0 ≤ pS * H + cS → pS * H + cS ≤ δ → 0 < cL → Lex.HumanRights.directLoss pS H cS < Lex.Regulation.exhaustDelayLoss qL pS H cL cS δ

def E03_69_c4 : Prop :=
  ∀ (qL pS H cL cS : ℝ), Lex.HumanRights.exhaustLoss qL pS H cL cS ≤ Lex.HumanRights.directLoss pS H cS ↔ cL ≤ (1 - qL) * (pS * H + cS)

def E03_69 : Prop :=
  E03_69_c1 ∧ E03_69_c2 ∧ E03_69_c3 ∧ E03_69_c4

theorem E03_69_holds : E03_69 := by
  unfold E03_69
  exact ⟨(by unfold E03_69_c1; exact @Lex.Regulation.exhaust_futile), (by unfold E03_69_c2; exact @Lex.Regulation.exhaust_delay_iff), (by unfold E03_69_c3; exact @Lex.Regulation.exhaust_irreparable), (by unfold E03_69_c4; exact @Lex.HumanRights.exhaust_le_direct_iff)⟩

def E03_70_c1 : Prop :=
  ∀ (c e v S cB : ℝ), c + e * v ≤ Min.min v (e * S + cB) ↔ c + e * v ≤ v ∧ c + e * v ≤ e * S + cB

def E03_70_c2 : Prop :=
  ∀ (c e v S cB : ℝ), v ≤ e * S + cB → (c + e * v ≤ Min.min v (e * S + cB) ↔ c ≤ (1 - e) * v)

def E03_70_c3 : Prop :=
  ∀ (eN eL H Wt : ℝ), eL * H + Wt < eN * H ↔ Wt < (eN - eL) * H

def E03_70 : Prop :=
  E03_70_c1 ∧ E03_70_c2 ∧ E03_70_c3

theorem E03_70_holds : E03_70 := by
  unfold E03_70
  exact ⟨(by unfold E03_70_c1; exact @Lex.Regulation.preenforcement_iff), (by unfold E03_70_c2; exact @Lex.Regulation.preenforcement_of_high_sanction), (by unfold E03_70_c3; exact @Lex.Regulation.ripe_iff)⟩

def E03_72_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lF : C.Law) (h : Lex.ResidueRules.AppealOption C lA lF), (∃ s b, 0 < h.gain s b) → C.Superior lA lF

def E03_72_c2 : Prop :=
  ∀ (ι : Type) (U S : Finset ι) (g : ι → ℝ), S ⊆ U → LE.le (α := ℝ) (∑ i ∈ S, g i) (∑ i ∈ U with 0 < g i, g i)

def E03_72_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (e r e' : ℝ) (Lad : Lex.Courts.Ladder C), Lad.E = Lex.Courts.errAfter e r e' → Lad.Progressive → 0 < e * r - (1 - e) * e' → 0 < 1 - r - e' → 1 - r - e' < 1 → 0 < Lad.stake → 0 < Lad.perRung → ∃ k, (∀ j < k, Lad.perRung ≤ Lad.stake * Lex.Courts.drop (Lex.Courts.errAfter e r e') j) ∧ Lad.stake * Lex.Courts.drop (Lex.Courts.errAfter e r e') k < Lad.perRung ∧ ∀ n ≤ Lad.K, C.Justified (Lad.lay n) ↔ Min.min k Lad.K ≤ n

def E03_72_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (e r e' : ℝ) (Lad : Lex.Courts.Ladder C), Lad.E = Lex.Courts.errAfter e r e' → Lad.Progressive → 0 < e * r - (1 - e) * e' → -1 ≤ 1 - r - e' → 1 - r - e' ≤ 0 → 0 < Lad.stake → 0 < Lad.perRung → ∃ k ≤ 1, (∀ j < k, Lad.perRung ≤ Lad.stake * Lex.Courts.drop (Lex.Courts.errAfter e r e') j) ∧ Lad.stake * Lex.Courts.drop (Lex.Courts.errAfter e r e') k < Lad.perRung ∧ ∀ n ≤ Lad.K, C.Justified (Lad.lay n) ↔ Min.min k Lad.K ≤ n ∧ n ≤ 1

def E03_72_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (P : Type) (Pl : Lex.CourtsChain.PolicyLadder C P), Pl.Progressive → 0 < Pl.stake → 0 < Pl.perUnit → ∀ (π : P), C.Justified (Pl.lay π) ↔ (∀ (π' : P), Pl.cost π' < Pl.cost π → Pl.E π < Pl.E π') ∧ ∀ (π' : P), Pl.cost π ≤ Pl.cost π' → Pl.E π' < Pl.E π → (Pl.E π - Pl.E π') * Pl.stake < (Pl.cost π' - Pl.cost π) * Pl.perUnit

def E03_72 : Prop :=
  E03_72_c1 ∧ E03_72_c2 ∧ E03_72_c3 ∧ E03_72_c4 ∧ E03_72_c5

theorem E03_72_holds : E03_72 := by
  unfold E03_72
  exact ⟨(by unfold E03_72_c1; exact @Lex.ResidueRules.AppealOption.superior), (by unfold E03_72_c2; exact @Lex.MinChoices.screen_best), (by unfold E03_72_c3; exact @Lex.Courts.appeal_layers), (by unfold E03_72_c4; exact @Lex.AppealsOscillating.appeal_layers_oscillating), (by unfold E03_72_c5; exact @Lex.CourtsChain.PolicyLadder.justified_iff)⟩

def E03_74_c1 : Prop :=
  ∀ (e r r' e' : ℝ), Lex.Courts.errAfter e r e' 1 - Lex.Courts.errAfter e r' e' 1 = e * (r' - r)

def E03_74_c2 : Prop :=
  ∀ (e r r' e' e'' : ℝ), 0 ≤ e → e ≤ 1 → r ≤ r' → e'' ≤ e' → Lex.Courts.drop (Lex.Courts.errAfter e r e') 0 ≤ Lex.Courts.drop (Lex.Courts.errAfter e r' e'') 0

def E03_74 : Prop :=
  E03_74_c1 ∧ E03_74_c2

theorem E03_74_holds : E03_74 := by
  unfold E03_74
  exact ⟨(by unfold E03_74_c1; exact @Lex.Adjudication.reasons_gap), (by unfold E03_74_c2; exact @Lex.Administration.reasons_raise_review)⟩

def E03_75_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lF : C.Law) (h : Lex.ResidueRules.AppealOption C lA lF), (∃ s b, 0 < h.gain s b) → C.Superior lA lF

def E03_75_c2 : Prop :=
  ∀ (ι : Type) (U S : Finset ι) (g : ι → ℝ), S ⊆ U → LE.le (α := ℝ) (∑ i ∈ S, g i) (∑ i ∈ U with 0 < g i, g i)

def E03_75_c3 : Prop :=
  Lex.FourLimits.C₅.Superior (Lex.JointSociety.lStar, Lex.FourLimits.kClosed) Lex.FourLimits.pStar

def E03_75_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (e r e' : ℝ) (l l' : C.Law) (R : Lex.Courts.Reform C l l') (case : W.Being → ℝ), (∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = e * case b ∧ Lex.Courts.mass C R.wrong' b = Lex.Courts.errAfter e r e' 1 * case b) → (e * r - (1 - e) * e') * R.stake case < R.burden → ¬C.Superior l' l

def E03_75 : Prop :=
  E03_75_c1 ∧ E03_75_c2 ∧ E03_75_c3 ∧ E03_75_c4

theorem E03_75_holds : E03_75 := by
  unfold E03_75
  exact ⟨(by unfold E03_75_c1; exact @Lex.ResidueRules.AppealOption.superior), (by unfold E03_75_c2; exact @Lex.MinChoices.screen_best), (by unfold E03_75_c3; exact @Lex.FourLimits.closed_superior), (by unfold E03_75_c4; exact @Lex.Courts.appeal_rejected)⟩

end Lex.Clauses.Qual.Annex
