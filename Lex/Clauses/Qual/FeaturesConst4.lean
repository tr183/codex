import Lex.SettledFamilies

open Filter

namespace Lex
namespace Clauses
namespace Qual

variable {W : World}

def RecordDutyRule (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l'), R.Progressive → ∀ δ : W.Being → ℝ,
    (∀ b ∈ R.parties, Courts.mass C R.wrong' b = Courts.mass C R.wrong b - δ b) →
    (∀ b ∈ R.parties, 0 ≤ δ b) →
    R.burden < ∑ b ∈ R.parties, C.chance b * R.L b * δ b → C.Superior l' l

theorem recordDutyRule (C : Contract W) : RecordDutyRule C :=
  fun _ _ R hp δ hδ hδ0 hk => SettledFamilies.record_duty_superior R hp δ hδ hδ0 hk

def ChecksRule (C : Contract W) (I : Institutions C) (t : ℝ) : Prop :=
  ∀ (lC lU : C.Law) (a : C.Act), Contract.stepFreedom C I {l | C.Justified l} = {lC, lU} →
    Contract.CheckedC C I.holder I.toControl lC → C.coercive a →
    (∀ o o', o ∈ C.needs lU a → o' ∈ C.needs lU a → I.toControl.Same (I.holder o) (I.holder o')) →
    C.Cascade I t = {lC}

theorem checksRule (C : Contract W) (I : Institutions C) (t : ℝ) : ChecksRule C I t :=
  fun _ _ _ h2 hC ha hU => SettledFamilies.checks_settle_unilateral h2 hC ha hU

def FreedomRule (C : Contract W) (I : Institutions C) (t : ℝ) : Prop :=
  ∀ (lK lF : C.Law) (b : W.Being) (x : W.Liberty), {l | C.Justified l} = {lK, lF} → ¬ C.free lK b x →
    I.lift lK b x = lF → lF ∈ C.feasible → (∀ᶠ T in atTop, C.value T id lK ≤ C.value T id lF) →
    Contract.WeighedFreedomStrict C I.competent I.lift lF →
    ¬ (Contract.VeiledProtects C lK ∧ ¬ Contract.VeiledProtects C lF) → C.Cascade I t = {lF}

theorem freedomRule (C : Contract W) (I : Institutions C) (t : ℝ) : FreedomRule C I t :=
  fun _ _ _ _ hJ hx hl hf hu hF h1 => (SettledFamilies.freedom_settles (t := t) hJ hx hl hf hu hF).2 h1

end Qual
end Clauses
end Lex
