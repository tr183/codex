import Lex.Clauses.Qual.FeaturesConst4
import Lex.Environment
import Lex.Representation
import Lex.CostBenefit
import Lex.ConstFamiliesII
import Lex.Animals
import Lex.MinCascade
import Lex.Education
import Lex.ConstGapsII
import Lex.PublicDebt
import Lex.Finance

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A126

variable {W : World}

def C126_2 (C : Contract W) : Prop :=
  Environment.OneEarth C → ∀ ê t a c ρ : ℝ, Environment.MattersEnough C ê t a c ρ →
    ∀ lS l : C.Law, lS ∈ C.feasible → (∀ s b, t ≤ C.welfare lS s b) → C.Justified l →
      ¬ ∃ δ > 0, ∀ s, ∀ᶠ n in atTop, C.env l s .earth n ≤ ê - δ

theorem C126_2_iff (C : Contract W) : C126_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ hE _ _ _ _ _ hM _ _ hSf hS h => Environment.justified_not_below_for_good hE hM hSf hS h⟩

def C126_3 (C : Contract W) : Prop :=
  ∀ l : C.Law, C.Justified l → Environment.Frugal C → ∀ p, Environment.LaterGain C p → ∀ s n,
    C.use l s p n = Contract.taken C l s p n

theorem C126_3_iff (C : Contract W) : C126_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ h hF _ hG s n => Environment.no_waste h hF hG s n⟩

def C126_5 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (l l' : C.Law) (a c g L : ℝ), Representation.TwoGroup C (Representation.Present W) l l' a c g L →
    Representation.EveryLaterHuman W → C.Superior l' l

theorem C126_5_iff (C : Contract W) [Nonempty C.State] : C126_5 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ h hW => Representation.permanent_loss_rejected h hW⟩

def C126_6 : Prop :=
  ∀ δ : ℝ, δ < 2 / 3 → CostBenefit.Models.discC.Superior true false ∧ ¬ CostBenefit.Models.discC.Justified false

theorem C126_6_iff : C126_6 ↔ True :=
  ⟨fun _ => trivial, fun _ _ hδ => ⟨(CostBenefit.Models.discounting_rejected hδ).2.1,
    (CostBenefit.Models.discounting_rejected hδ).2.2.1⟩⟩

def C126_7 : Prop := ∀ a b : ℝ, 0 < b → b < a → 1 / 2 < a / (a + b)

theorem C126_7_iff : C126_7 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ hb hab => ConstFamiliesII.majority_void hb hab⟩

end A126

section A127

variable {W : World}

theorem floor_of_undom {C : Contract W} {t : ℝ} {Ps : List (C.Law → Prop)} {S : Set C.Law}
    (hF : Contract.Floor C t ∈ Ps) (htop : ∃ a ∈ S, Contract.Floor C t a ∧ ∀ P ∈ Ps, ∀ b ∈ S, P b → P a)
    {l : C.Law} (hl : l ∈ MinCascade.undom Ps S) : Contract.Floor C t l := by
  obtain ⟨a, ha, hfa, hall⟩ := htop
  by_contra hfl
  exact hl.2 a ha ⟨fun P hP hPl => hall P hP l hl.1 hPl, Contract.Floor C t, hF, hfa, hfl⟩

theorem floor_of_undom_outdone {C : Contract W} {t : ℝ} {Ps : List (C.Law → Prop)} {S : Set C.Law}
    (hF : Contract.Floor C t ∈ Ps)
    (hout : ∀ b ∈ S, ¬ Contract.Floor C t b → ∃ a ∈ S, Contract.Floor C t a ∧ ∀ P ∈ Ps, P b → P a)
    {l : C.Law} (hl : l ∈ MinCascade.undom Ps S) : Contract.Floor C t l := by
  by_contra hfl
  obtain ⟨a, ha, hfa, hall⟩ := hout l hl.1 hfl
  exact hl.2 a ha ⟨hall, Contract.Floor C t, hF, hfa, hfl⟩

def C127_3 (C : Contract W) (I : Institutions C) (t : ℝ) : Prop :=
  (∀ (Ps : List (C.Law → Prop)) (S : Set C.Law), Contract.Floor C t ∈ Ps →
    (∀ b ∈ S, ¬ Contract.Floor C t b → ∃ a ∈ S, Contract.Floor C t a ∧ ∀ P ∈ Ps, P b → P a) →
    ∀ l ∈ MinCascade.undom Ps S, Contract.Floor C t l) ∧
  ((∃ l ∈ Contract.cascadeRights C I, Contract.Floor C t l) → ∀ l ∈ Contract.Cascade C I t, Contract.Floor C t l) ∧
  (Environment.OneEarth C → ∀ e0 a c ρ : ℝ, (∀ l s, C.env l s .earth 0 = e0) → Environment.MattersEnough C e0 t a c ρ →
    0 < a → ∀ l : C.Law, (∀ s b, t ≤ C.welfare l s b) → C.ProtectsEnv l)

theorem C127_3_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C127_3 C I t ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ hF hout _ hl => floor_of_undom_outdone hF hout hl,
    fun h _ hl => Contract.cascade_floor h hl,
    fun hE _ _ _ _ hpres hM ha _ hfl => Environment.protectsEnv_of_floor hE hpres hM ha hfl⟩⟩

def C127_4 (C : Contract W) (I : Institutions C) (t : ℝ) : Prop :=
  (∀ (Ps : List (C.Law → Prop)) (S : Set C.Law), Contract.Floor C t ∈ Ps →
    (∃ a ∈ S, Contract.Floor C t a ∧ ∀ P ∈ Ps, ∀ b ∈ S, P b → P a) →
    ∀ l ∈ MinCascade.undom Ps S, ∀ (p : Place) (h : ℝ → ℝ) (P : W.Being → Prop) (e₀ : ℝ),
      Contract.Dependent C l p h P → (∀ e, e < e₀ → h e < t) → ∀ s n, e₀ ≤ C.env l s p n) ∧
  ((∃ l ∈ Contract.cascadeRights C I, Contract.Floor C t l) → ∀ l ∈ Contract.Cascade C I t,
    ∀ (p : Place) (h : ℝ → ℝ) (P : W.Being → Prop) (e₀ : ℝ), Contract.Dependent C l p h P →
      (∀ e, e < e₀ → h e < t) → ∀ s n, e₀ ≤ C.env l s p n)

theorem C127_4_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C127_4 C I t ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ hF htop _ hl _ _ _ _ hD hlow s n =>
      Contract.floor_protects_habitat (floor_of_undom hF htop hl) hD hlow s n,
    fun hfl _ hl _ _ _ _ hD hlow s n => Animals.cascade_protects_habitat hfl hl hD hlow s n⟩⟩

end A127

section A129

variable {W : World}

def C129_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lR lP : C.Law) (v : ℝ) (s₀ : C.State) (b₀ : W.Being), Contract.Pool C G lR lP v →
    b₀ ∈ G → C.welfare lR s₀ b₀ < v → C.Superior lP lR

theorem C129_2_iff (C : Contract W) : C129_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ h hb hlow => h.superior hb hlow⟩

end A129

section A130

variable {W : World}

def C130_6 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lF lE : C.Law), Contract.GuardianCheck C k t lF lE → W.actor k → lE ∈ C.feasible →
    C.Superior lE lF ∧ ¬ C.Justified lF

theorem C130_6_iff (C : Contract W) : C130_6 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ h hk hE =>
    ⟨Education.compulsory_superior h hk, Education.parentalAbsolute_not_justified h hk hE⟩⟩

def C130_6_ends (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) :
    Prop :=
  ∀ (l : C.Law) (b : W.Being) (x : W.Liberty), (∀ s, compt s b) → ¬ C.free l b x → lift l b x ∈ C.feasible →
    (∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c) →
    (∃ s, C.welfare l s b < C.welfare (lift l b x) s b) → ¬ Contract.ExAnteFreedom C compt lift l

theorem C130_6_ends_iff (C : Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) : C130_6_ends C compt lift ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ hb hx hf ho hg => Education.compulsion_ends_with_capacity hb hx hf ho hg⟩

end A130

section A132

variable {W : World}

def C132_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lf lr : C.Law) (base : W.Being → ℝ) (m : ℝ) (y : C.State → ℝ) (r : W.Being) (Sstar : ℝ),
    Contract.Regulation C G lf lr base m y → C.Justified lr → lf ∈ C.feasible → G.Nonempty → W.actor r →
    (∀ s, y s ≤ Sstar) → (∀ s, C.bad s r → y s < Sstar) → m < Sstar

theorem C132_1_iff (C : Contract W) : C132_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ hR h hlf hG hr hle hcap => hR.needs_failure h hlf hG hr hle hcap⟩

def C132_4 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lf lr : C.Law) (base : W.Being → ℝ) (m : ℝ) (y : C.State → ℝ) (s1 : C.State),
    Contract.Regulation C G lf lr base m y → G.Nonempty →
    (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s → y s1 < m → lf ∈ C.feasible →
    lr ∈ C.feasible → (∀ l ∈ C.feasible, l ≠ lf → l ≠ lr → ConstGapsII.Blocked C l lf ∧ ConstGapsII.Blocked C l lr) →
    C.Justified lf ∧ C.Justified lr

theorem C132_4_iff (C : Contract W) : C132_4 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ hR hG hgt hs1 hf hr hmenu =>
    ConstGapsII.Regulation.both_justified_of_cautious hR hG hgt hs1 hf hr hmenu⟩

def C132_4_self (C : Contract W) : Prop :=
  ∀ (b : W.Being) (lf lr : C.Law) (base : W.Being → ℝ) (m : ℝ) (y : C.State → ℝ) (compt : C.State → W.Being → Prop)
    (lb : C.Law), Contract.Regulation C {b} lf lr base m y → (∀ s, compt s b) →
    (∀ s c, C.welfare lb s c = C.welfare lf s c) →
    ¬ ∀ᶠ T in atTop, Contract.valueP C T id (Contract.judged C compt lr lb b) < C.value T id lr

theorem C132_4_self_iff (C : Contract W) : C132_4_self C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ hR hall hlb => ConstGapsII.Regulation.self_protection_fails hR hall hlb⟩

def C132_4_neg (C : Contract W) (I : Institutions C) (t : ℝ) : Prop := FreedomRule C I t

theorem C132_4_neg_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C132_4_neg C I t ↔ True :=
  ⟨fun _ => trivial, fun _ => freedomRule C I t⟩

end A132

section A133

variable {W : World}

def C133_1 (C : Contract W) : Prop := RecordDutyRule C

theorem C133_1_iff (C : Contract W) : C133_1 C ↔ True := ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

def C133_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ {ι : Type} (G : Finset W.Being) (lB lS : C.Law) (Y : Finset ι) (w g : ι → ℝ) (m : ℝ) (h : ℝ → ℝ)
    (κ base : W.Being → ℝ), PublicDebt.Smoothing C G lB lS Y w g m h κ base → ConvexOn ℝ Set.univ h →
    (∀ t ∈ Y, 0 ≤ w t) → ∑ t ∈ Y, w t = 1 → ∑ t ∈ Y, w t * g t = m → h m < ∑ t ∈ Y, w t * h (g t) →
    (∃ b ∈ G, 0 < κ b) → lS ∈ C.feasible → C.Superior lS lB ∧ ¬ C.Justified lB

theorem C133_2_iff (C : Contract W) [Nonempty C.State] : C133_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ hS hh hw h1 hm hgap hκ hlS => hS.superior hh hw h1 hm hgap hκ hlS⟩

def C133_3 (C : Contract W) : Prop :=
  ∀ (F : Finset W.Being) (l0 lI : C.Law) (ρ c : ℝ), PublicDebt.Invest C F l0 lI ρ c → c ≤ ρ →
    C.Prefers lI l0 ∧ ¬ C.Superior l0 lI

theorem C133_3_iff (C : Contract W) : C133_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ h hρ => PublicDebt.golden_rule h hρ⟩

def C133_6 (C : Contract W) (I : Institutions C) (t : ℝ) : Prop := ChecksRule C I t

theorem C133_6_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C133_6 C I t ↔ True :=
  ⟨fun _ => trivial, fun _ => checksRule C I t⟩

end A133

section A134

variable {W : World}

def C134_2 (C : Contract W) (I : Institutions C) (t : ℝ) : Prop := ChecksRule C I t

theorem C134_2_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C134_2 C I t ↔ True :=
  ⟨fun _ => trivial, fun _ => checksRule C I t⟩

end A134

section A135

variable {W : World}

def C135_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lN lD : C.Law) (κ : ℝ), (∀ s, ∀ b ∈ G, C.welfare lD s b = C.welfare lN s b - κ) →
    (∀ s b, b ∉ G → C.welfare lD s b = C.welfare lN s b) → 0 < κ → G.Nonempty → lN ∈ C.feasible →
    ¬ C.Justified lD

theorem C135_2_iff (C : Contract W) [Nonempty C.State] : C135_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hD hout hκ hG hlN => PublicDebt.dependent_audit_not_justified hD hout hκ hG hlN⟩

def C135_3 (C : Contract W) (I : Institutions C) (t : ℝ) : Prop := ChecksRule C I t

theorem C135_3_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C135_3 C I t ↔ True :=
  ⟨fun _ => trivial, fun _ => checksRule C I t⟩

end A135

section A136

variable {W : World}

def C136_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lD lI : C.Law) (base : W.Being → ℝ) (b : ℝ) (_s₀ : C.State),
    Finance.Monetary C G lD lI base b → b ≠ 0 → G.Nonempty → C.Superior lI lD

theorem C136_1_iff (C : Contract W) : C136_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ s₀ h hb hG => h.superior hb hG s₀⟩

end A136

end Const
end Qual
end Clauses
end Lex
