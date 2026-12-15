import Lex.Clauses.Qual.FeaturesConst4
import Lex.ConstFamiliesII
import Lex.Application
import Lex.PremisesDerived

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A137_146

variable {W : World}

def C137_2 (C : Contract W) : Prop := RecordDutyRule C

theorem C137_2_iff (C : Contract W) : C137_2 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C137_3 (C : Contract W) : Prop := RecordDutyRule C

theorem C137_3_iff (C : Contract W) : C137_3 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C138_1 (C : Contract W) : Prop := RecordDutyRule C

theorem C138_1_iff (C : Contract W) : C138_1 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C138_2 (C : Contract W) : Prop := RecordDutyRule C

theorem C138_2_iff (C : Contract W) : C138_2 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C138_4 : Prop := ∀ R x₁ x₂ : ℝ, 0 < R → x₁ = R → x₂ = R → ¬ x₁ + x₂ ≤ R

theorem C138_4_iff : C138_4 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ hR h₁ h₂ => ConstFamiliesII.common_resource hR h₁ h₂⟩

def C138_4_account (C : Contract W) : Prop := RecordDutyRule C

theorem C138_4_account_iff (C : Contract W) : C138_4_account C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C139_1 (C : Contract W) : Prop := RecordDutyRule C

theorem C139_1_iff (C : Contract W) : C139_1 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C139_2 (C : Contract W) : Prop := RecordDutyRule C

theorem C139_2_iff (C : Contract W) : C139_2 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C139_3 (C : Contract W) : Prop :=
  (∀ (lOpt lNone : C.Law) (h k : W.Being → ℝ),
    (∀ s b, C.welfare lOpt s b = C.welfare lNone s b + max (h b - k b) 0) → C.Prefers lOpt lNone) ∧
  RecordDutyRule C

theorem C139_3_iff (C : Contract W) : C139_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ h k hw => SettledFamilies.option_prefers h k hw, recordDutyRule C⟩⟩

def C140_1 (C : Contract W) : Prop := RecordDutyRule C

theorem C140_1_iff (C : Contract W) : C140_1 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C140_4 (C : Contract W) : Prop := RecordDutyRule C

theorem C140_4_iff (C : Contract W) : C140_4 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C140_6 : Prop :=
  ∀ {Θ X : Type} [Fintype Θ] [Fintype X] [DecidableEq X] (pq : Θ → X → ℝ) (uA uB : Θ → (ℝ → ℝ) → ℝ) (k : ℝ)
    (T : Finset X),
    (∀ x ∈ T, ∀ φ, Chooser φ → 0 ≤ PremisesDerived.gain pq (fun θ => uA θ φ) (fun θ => uB θ φ) k x) →
    ∀ φ, Chooser φ →
      PremisesDerived.vFixed pq (fun θ => uA θ φ) ≤ PremisesDerived.vReview pq (fun θ => uA θ φ) (fun θ => uB θ φ) k T

theorem C140_6_iff : C140_6 ↔ True :=
  ⟨fun _ => trivial, fun _ => fun pq uA uB k T hT => PremisesDerived.review_every_chooser pq uA uB k T hT⟩

def C141_12 (C : Contract W) : Prop := RecordDutyRule C

theorem C141_12_iff (C : Contract W) : C141_12 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C141_3 (C : Contract W) : Prop := RecordDutyRule C

theorem C141_3_iff (C : Contract W) : C141_3 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C142_12 (C : Contract W) : Prop := RecordDutyRule C

theorem C142_12_iff (C : Contract W) : C142_12 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C142_3 (C : Contract W) : Prop := RecordDutyRule C

theorem C142_3_iff (C : Contract W) : C142_3 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C142_4 (C : Contract W) : Prop := RecordDutyRule C

theorem C142_4_iff (C : Contract W) : C142_4 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C143_1 (C : Contract W) : Prop := RecordDutyRule C

theorem C143_1_iff (C : Contract W) : C143_1 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C143_2 (C : Contract W) : Prop := RecordDutyRule C

theorem C143_2_iff (C : Contract W) : C143_2 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C144_1 : Prop :=
  ∀ ρ q₁ q₂ : ℝ, ρ ≤ 1 → 0 ≤ q₁ → 0 ≤ q₂ →
    ρ ≤ ρ + (1 - ρ) * q₁ * q₂ ∧ ∀ q : ℝ, 0 ≤ q → ∀ n : ℕ, ρ ≤ ρ + (1 - ρ) * q ^ n

theorem C144_1_iff : C144_1 ↔ True :=
  ⟨fun _ => trivial, fun _ ρ q₁ q₂ hρ h₁ h₂ => Application.common_cause_floor ρ q₁ q₂ hρ h₁ h₂⟩

def C144_12_duty (C : Contract W) : Prop := RecordDutyRule C

theorem C144_12_duty_iff (C : Contract W) : C144_12_duty C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C144_3 (C : Contract W) (I : Institutions C) (t : ℝ) : Prop := ChecksRule C I t

theorem C144_3_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C144_3 C I t ↔ True :=
  ⟨fun _ => trivial, fun _ => checksRule C I t⟩

def C144_4 : Prop := ∀ π L : ℝ, 0 < L → π * L / (π * L + (1 - π) * L) = π

theorem C144_4_iff : C144_4 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ hL => ConstFamiliesII.uninformative_posterior hL⟩

def C145_1 (C : Contract W) : Prop := RecordDutyRule C

theorem C145_1_iff (C : Contract W) : C145_1 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C145_2 (C : Contract W) : Prop := RecordDutyRule C

theorem C145_2_iff (C : Contract W) : C145_2 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C145_3 (C : Contract W) (I : Institutions C) (t : ℝ) : Prop := ChecksRule C I t

theorem C145_3_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C145_3 C I t ↔ True :=
  ⟨fun _ => trivial, fun _ => checksRule C I t⟩

def C145_4 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ) (r0 r2 : ℝ),
    (∀ b ∈ R.parties, 0 ≤ case b) → r2 ≤ r0 →
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = r0 * case b ∧ Courts.mass C R.wrong' b = r2 * case b) →
    R.burden < ∑ b ∈ R.parties, C.chance b * R.L b * ((r0 - r2) * case b) → C.Superior l' l

theorem C145_4_iff (C : Contract W) : C145_4 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R hp _ _ _ hc hr h hk => ConstFamiliesII.board_beside_superior R hp hc hr h hk⟩

def C146_1 (C : Contract W) : Prop := RecordDutyRule C

theorem C146_1_iff (C : Contract W) : C146_1 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C146_23 : Prop :=
  ∀ φ : ℝ → ℝ, Chooser φ → ∀ p w g d c : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ c → p * g = (1 - p) * d →
    p * φ (w + g - c) + (1 - p) * φ (w - d) ≤ φ w

theorem C146_23_iff : C146_23 ↔ True :=
  ⟨fun _ => trivial, fun _ _ hφ _ _ _ _ _ hp0 hp1 hc hz => ConstFamiliesII.dated_prefers hφ hp0 hp1 hc hz⟩

def C146_2_date (C : Contract W) : Prop := RecordDutyRule C

theorem C146_2_date_iff (C : Contract W) : C146_2_date C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

end A137_146

end Const
end Qual
end Clauses
end Lex
