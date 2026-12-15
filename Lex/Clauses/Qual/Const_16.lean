import Lex.DueProcess
import Lex.TraitThreshold
import Lex.Evidence
import Lex.CriminalProcedure
import Lex.ResidueRules
import Lex.ProcedureError
import Lex.Courts
import Lex.SettledFamilies

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A40

variable {W : World}

def C40_1_eq (C : Contract W) : Prop :=
  ∀ {E E' : Type} [DecidableEq E] [Fintype E] [DecidableEq E'] [Fintype E'] (T : DueProcess.Trial C E)
    (T' : DueProcess.Trial C E'), ∑ e, T.pG e = ∑ e, T'.pG e

theorem C40_1_eq_iff (C : Contract W) (hE : C.EqualBadChance) : C40_1_eq C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ T T' => T.prior_eq hE T'⟩

end A40

def C40_1 : Prop :=
  ∀ P : TraitThreshold.Population, P.T.p ≤ 1 / 2 → P.T.H ≤ P.T.c →
    ∀ φ : ℝ → ℝ, Chooser φ → P.targeting φ ≤ P.blindNone φ

theorem C40_1_iff : C40_1 ↔ True :=
  ⟨fun _ => trivial, fun _ P hp hHc => TraitThreshold.Instances.presumption_kind_blind_G3 P hp hHc⟩

section A40b

variable {W : World}

def C40_2_evid (C : Contract W) : Prop :=
  ∀ {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial C E), T.Severe → 0 < T.cost₂ id →
    T.cost₂ id * ∑ e', T.pG e' < T.cost₁ id * ∑ e', T.pI e' →
    ∀ (r : Finset E), C.Justified (T.law r) → ∀ e ∈ r, 0 < T.pG e + T.pI e →
      T.pI e * ∑ e', T.pG e' < T.pG e * ∑ e', T.pI e'

theorem C40_2_evid_iff (C : Contract W) : C40_2_evid C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ T hS h₂ hp _ hj _ he hposs => T.needs_evidence hS h₂ hp hj he hposs⟩

def C40_2_acq (C : Contract W) : Prop :=
  ∀ {E : Type} [DecidableEq E] [Fintype E] [Subsingleton E] (T : DueProcess.Trial C E), T.Severe →
    0 < T.cost₂ id → T.cost₂ id * ∑ e', T.pG e' < T.cost₁ id * ∑ e', T.pI e' →
    ∀ (r : Finset E), C.Justified (T.law r) → r = ∅

theorem C40_2_acq_iff (C : Contract W) : C40_2_acq C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ T hS h₂ hp _ hj => T.acquits_without_evidence hS h₂ hp hj⟩

def C40_3 (C : Contract W) : Prop :=
  BadMinority C → ∀ {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial C E), T.cost₂ id ≤ T.cost₁ id →
    T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e ∧
    (T.Severe → 0 < T.cost₂ id → ∀ (r : Finset E), C.Justified (T.law r) →
      (Subsingleton E → r = ∅) ∧ ∀ e ∈ r, 0 < T.pG e + T.pI e → T.pI e * ∑ e', T.pG e' < T.pG e * ∑ e', T.pI e')

theorem C40_3_iff (C : Contract W) : C40_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ hG _ _ _ T hc => ⟨DueProcess.Trial.prior_below_of_badMinority hG T hc,
    fun hS h₂ _ hj => ⟨fun _ => DueProcess.Trial.acquits_of_badMinority hG T hS h₂ hc hj,
      fun _ he hposs => DueProcess.Trial.needs_evidence_of_badMinority hG T hS h₂ hc hj he hposs⟩⟩⟩

def C40_5 (C : Contract W) : Prop :=
  ∀ B : Evidence.Burden C, BadMinority C → (∀ s, B.claim s ↔ C.bad s B.defendant) → W.actor B.defendant →
    C.Superior B.onClaimant B.onDefendant

theorem C40_5_iff (C : Contract W) : C40_5 C ↔ True :=
  ⟨fun _ => trivial, fun _ B hB hc hact => B.on_accusation hB hc hact⟩

def C40_6 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (V : DueProcess.Verdicts C l l'), V.OffBad → V.Severe → 0 ≤ V.dG →
    (C.chance V.victim * V.harm - C.chance V.accused * V.pen) * V.dG < C.chance V.accused * V.pen * V.dI →
    C.Superior l' l

theorem C40_6_iff (C : Contract W) : C40_6 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ V hO hS hG hw => V.silence_superior hO hS hG hw⟩

def C40_7 (C : Contract W) : Prop :=
  ∀ {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial C E), T.Severe → 0 < T.cost₂ id →
    ∀ (r : Finset E) (retried : E), retried ∈ r → 0 < T.pG retried + T.pI retried → T.post retried < T.tOf id →
      ¬ C.Justified (T.law r)

theorem C40_7_iff (C : Contract W) : C40_7 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ T hS h₂ _ _ he hp hlt => CriminalProcedure.retry_not_justified T hS h₂ he hp hlt⟩

def C40_8 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l'), R.Progressive → R.Lowers → R.burden < R.gain → C.Superior l' l

theorem C40_8_iff (C : Contract W) : C40_8 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R hp hl h => CriminalProcedure.habeas_superior R hp hl h⟩

end A40b

def C40_9 : Prop :=
  ∀ e₀ lam d σ : ℝ, e₀ < 1 / 2 → 0 < lam → lam < 1 → 0 ≤ d → 0 < σ →
    StrictMono (CriminalProcedure.errDelay e₀ lam) ∧
      StrictMono fun τ : ℕ => d * τ + σ * CriminalProcedure.errDelay e₀ lam τ

theorem C40_9_iff : C40_9 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ he hl0 hl1 hd hσ => ⟨CriminalProcedure.errDelay_strictMono he hl0 hl1,
    CriminalProcedure.delay_cost_strictMono hd hσ he hl0 hl1⟩⟩

section A41

variable {W : World}

def C41_1 (C : Contract W) : Prop :=
  ∀ (lA lF : C.Law) (h : ResidueRules.AppealOption C lA lF),
    C.Prefers lA lF ∧ ((∃ s b, 0 < h.gain s b) → C.Superior lA lF)

theorem C41_1_iff (C : Contract W) : C41_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ h => ⟨h.prefers, h.superior⟩⟩

def C41_2_reasons (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l') (δ : W.Being → ℝ), R.Progressive →
    (∀ b ∈ R.parties, Courts.mass C R.wrong' b = Courts.mass C R.wrong b - δ b) → (∀ b ∈ R.parties, 0 ≤ δ b) →
    R.burden < ∑ b ∈ R.parties, C.chance b * R.L b * δ b → C.Superior l' l

theorem C41_2_reasons_iff (C : Contract W) : C41_2_reasons C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R δ hp hδ hδ0 hk => SettledFamilies.record_duty_superior R hp δ hδ hδ0 hk⟩

def C41_8 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l') (δ : W.Being → ℝ), R.Progressive →
    (∀ b ∈ R.parties, Courts.mass C R.wrong' b = Courts.mass C R.wrong b - δ b) → (∀ b ∈ R.parties, 0 ≤ δ b) →
    R.burden < ∑ b ∈ R.parties, C.chance b * R.L b * δ b → C.Superior l' l

theorem C41_8_iff (C : Contract W) : C41_8 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R δ hp hδ hδ0 hk => SettledFamilies.record_duty_superior R hp δ hδ hδ0 hk⟩

end A41

def C41_3_resp : Prop :=
  (∀ wF kR : ℝ, 0 < kR → wF - kR < wF) ∧ ∀ wF kR : ℝ, wF - kR + kR = wF

theorem C41_3_resp_iff : C41_3_resp ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ hk => ProcedureError.own_costs_respondent_loses hk,
    ProcedureError.respondent_costs_covered⟩⟩

def C41_3_abuse : Prop :=
  (∀ (p G kA F : ℝ) (abuse : Prop) [Decidable abuse], ¬ abuse →
      (ProcedureError.Appeals p G kA (if abuse then F else 0) ↔ ProcedureError.Appeals p G kA 0)) ∧
    ∀ G kA F : ℝ, 0 ≤ kA → 0 < F → ¬ ProcedureError.Appeals 0 G kA F

theorem C41_3_abuse_iff : C41_3_abuse ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ abuse _ hna => ProcedureError.abuse_charge_no_chill abuse hna,
    fun _ _ _ hkA hF => ProcedureError.abuse_charge_deters hkA hF⟩⟩

def C41_6 : Prop := ∀ (x r : ℝ) (T : ℕ), 0 < x → 0 < r → 1 ≤ T → x < x * (1 + r) ^ T

theorem C41_6_iff : C41_6 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ hx hr hT => ProcedureError.interest_needed hx hr hT⟩

section A41b

variable {W : World}

def C41_6_comp (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (E : Courts.ErrorComp C l l'), E.toTransfer.Progressive →
    E.toTransfer.levy ≤ E.toTransfer.relief → 0 < E.toTransfer.relief → C.Superior l' l

theorem C41_6_comp_iff (C : Contract W) : C41_6_comp C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ E hp h hr => E.superior hp h hr⟩

def C41_7 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (E : Courts.ErrorComp C l l'), E.toTransfer.Progressive →
    E.toTransfer.levy ≤ E.toTransfer.relief → 0 < E.toTransfer.relief → l' ∈ C.feasible → ¬ C.Justified l

theorem C41_7_iff (C : Contract W) : C41_7 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ E hp h hr hl' => E.uncompensated_not_justified hp h hr hl'⟩

end A41b

end Const
end Qual
end Clauses
end Lex
