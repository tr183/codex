import Lex.Clauses.Qual.Const_34
import Lex.Accountability
import Lex.PublicDebt

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A91

variable {W : World}

def C91_1 (C : Contract W) : Prop :=
  ∀ R : Accountability.Retention C, (1 + R.μ) * (R.X - R.ρ) < R.V → R.ρ < R.X → C.chance R.holder < R.h * R.χG →
    R.g₀ - R.h * R.ρ ≤ R.w₀ + R.ρ + R.V → ¬ C.Justified R.life

theorem C91_1_iff (C : Contract W) : C91_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ R hV hρX hw hp => R.life_not_justified hV hρX hw hp⟩

def C91_2 (C : Contract W) : Prop :=
  ∀ l l' : C.Law, FeaturesConst3.RecordDuty C l l' → C.Superior l' l

theorem C91_2_iff (C : Contract W) : C91_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ h => h.superior⟩

end A91

section A95

variable {W : World}

def C95 (C : Contract W) : Prop :=
  (∀ (Ps : List (C.Law → Prop)) (P : C.Law → Prop) (S : Set C.Law),
    (∀ Q ∈ Ps, ∀ a ∈ S, ∀ b ∈ S, (Q a ↔ Q b)) → MinCascade.undom (Ps ++ [P]) S = MinCascade.step S P) ∧
  (∀ (I : Institutions C) (t : ℝ) (lK lF : C.Law) (b : W.Being) (x : W.Liberty), {l | C.Justified l} = {lK, lF} →
    ¬ C.free lK b x → I.lift lK b x = lF → lF ∈ C.feasible →
    (∀ᶠ T in Filter.atTop, C.value T id lK ≤ C.value T id lF) →
    Contract.WeighedFreedomStrict C I.competent I.lift lF →
    ¬ (Contract.VeiledProtects C lK ∧ ¬ Contract.VeiledProtects C lF) → C.Cascade I t = {lF})

theorem C95_iff (C : Contract W) : C95 C ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun Ps P _ hc => MinCascade.undom_eq_step_of_single Ps P hc,
    fun _ _ _ _ _ _ hJ hx hlift hfeas hu hF h1 =>
    (SettledFamilies.freedom_settles (t := _) hJ hx hlift hfeas hu hF).2 h1⟩⟩

end A95

section A97

variable {W : World}

def C97_1 (C : Contract W) : Prop :=
  ∀ (lV lF : C.Law) (E E' : Concentration.Exposure C) (g w g' w' p q : ℝ) (m : ℕ), E.Gives lV g w →
    E'.Gives lF g' w' → 1 / 2 < p → p < 1 → q ≤ 1 / 2 → E.p = 1 - Majority.jury p m →
    E'.p = 1 - Elections.accForced p q m → w < g → g' ≤ g → w' ≤ w →
    C.Superior lV lF ∧ (lV ∈ C.feasible → ¬ C.Justified lF)

theorem C97_1_iff (C : Contract W) : C97_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ E E' _ _ _ _ _ _ _ hV hF hp hp1 hq hE hE' hwg hg hw =>
    ⟨Elections.voluntary_superior E E' hV hF hp hp1 hq hE hE' hwg hg hw,
     fun hf => Elections.compulsory_not_justified E E' hV hF hp hp1 hq hE hE' hwg hg hw hf⟩⟩

end A97

section A99

variable {W : World}

def C99_1 (C : Contract W) : Prop :=
  ∀ (E : Type) [DecidableEq E] (R : Accountability.Removal C E) (e : E) (r : Finset E), R.g ≤ R.w - R.L → e ∉ r →
    0 < R.net e → C.Superior (R.law (insert e r)) (R.law r)

theorem C99_1_iff (C : Contract W) : C99_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R _ _ hprog he hnet => R.add_superior hprog he hnet⟩

end A99

section A101

variable {W : World}

def C101_4 (C : Contract W) : Prop :=
  ∀ [Nonempty C.State] (G : Finset W.Being) (lB lL : C.Law) (base : C.State → ℝ) (a b c q : ℝ), C.TU G →
    lL ∈ C.feasible → (∀ s x, x ∉ G → C.welfare lB s x ≤ C.welfare lL s x) → 0 < b → q ≠ (a - c) / b →
    (∀ s, C.total G lB s = base s + Administration.nSurplus a b c q) →
    (∀ s, C.total G lL s = base s + Administration.nSurplus a b c ((a - c) / b)) → ¬ C.Justified lB

theorem C101_4_iff (C : Contract W) : C101_4 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ hTU hlL hout hb hq hB hL =>
    Administration.bureau_budget_not_justified hTU hlL hout hb hq hB hL⟩

end A101

section A102

variable {W : World}

def C102_6 (C : Contract W) : Prop :=
  (∀ (I : Institutions C) (l : C.Law), C.Justified l → MinCascade.CheckedWorth C I.holder I.toControl l) ∧
  (∀ (I : Institutions C) (t : ℝ) (lC lU : C.Law), Contract.stepFreedom C I {l | C.Justified l} = {lC, lU} →
    Contract.CheckedC C I.holder I.toControl lC → ¬ Contract.CheckedC C I.holder I.toControl lU →
    C.Cascade I t = {lC})

theorem C102_6_iff (C : Contract W) : C102_6 C ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ h => MinCascade.justified_checkedWorth h,
    fun _ _ _ _ h2 hC hU => SettledFamilies.checks_settles h2 hC hU⟩⟩

def C102_7 (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (R : Set C.Law)
    (l : C.Law), l ∈ Contract.OrderR C I t bySurrender irreversible R →
    (Contract.PaternalismRules C I.toLiberties bySurrender irreversible ∩ R ∩ C.feasible).Nonempty → l ∈ R

theorem C102_7_iff (C : Contract W) : C102_7 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ h hR => Contract.orderR_no_derogation h hR⟩

end A102

end Const
end Qual
end Clauses
end Lex
