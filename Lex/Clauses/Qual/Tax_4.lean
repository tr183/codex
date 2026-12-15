import Lex.Clauses.Qual.FeaturesTax
import Lex.Polities
import Lex.SocialInsurance
import Lex.TaxAdmin
import Lex.SettledFamilies
import Lex.International
import Lex.TaxInternational

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Tax

open Contract

variable {W : World} {C : Contract W}

def BailsOutAtDiscretion (C : Contract W) (lS : C.Law) : Prop :=
  ∃ (lH : C.Law) (G : Finset W.Being) (R ρ : ℝ) (base : C.State → W.Being → ℝ),
    Polities.SoftBudget C lS lH G R ρ base ∧ G.Nonempty ∧ ρ ≠ R ∧ lH ∈ C.feasible

def X31_1 (C : Contract W) : Prop := ∀ l, C.Justified l → ¬ BailsOutAtDiscretion C l

theorem X31_1_iff [Nonempty C.State] : X31_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ h ⟨_, _, _, _, _, hS, hG, hρ, hH⟩ => Polities.SoftBudget.not_justified hS hG hρ hH h⟩

def UnlinkedContributions (C : Contract W) (lX : C.Law) : Prop :=
  ∃ (G : Finset W.Being) (k0 : C.State → ℝ) (lC : C.Law) (x0 w τ v : ℝ),
    Contract.SharesGain C G lX lC ∧
    Contract.Surplus C G k0 lX (x0 + SocialInsurance.laborSurplus w ((1 - τ) * w)) ∧
    Contract.Surplus C G k0 lC (x0 + SocialInsurance.laborSurplus w ((1 - τ * (1 - v)) * w)) ∧
    (∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lC s b) ∧ 0 < v ∧ v ≤ 1 ∧ τ * w ≠ 0

def X23_1 (C : Contract W) : Prop := ∀ l, C.Justified l → ¬ UnlinkedContributions C l

theorem X23_1_iff [Nonempty C.State] : X23_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ h ⟨_, _, _, _, _, _, _, hS, hX, hC, hout, hv0, hv1, hτw⟩ =>
    SocialInsurance.unlinked_not_justified_of_sharesGain hS hX hC hout hv0 hv1 hτw h⟩

def ExposesTaxData (C : Contract W) (lE : C.Law) : Prop :=
  ∃ (lS : C.Law) (a d : W.Being), lS ∈ C.feasible ∧ Speech.Exposure C lE lS a d ∧ Speech.DirectHarmOnly C lE lS d ∅

def X34_3 (C : Contract W) : Prop := ∀ l, C.Justified l → ¬ ExposesTaxData C l

theorem X34_3_iff : X34_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ h ⟨_, _, _, hf, he, hD⟩ => TaxAdmin.exposure_not_justified hf he hD h⟩

def X41_4 {C : Contract W} (lS l : C.Law) : Prop := l = lS

theorem X41_4_iff {I : Institutions C} {t : ℝ} {lP lS : C.Law} {b : W.Being} {x : W.Liberty}
    (hJ : {l | C.Justified l} = {lP, lS}) (hx : ¬ C.free lP b x) (hlift : I.lift lP b x = lS)
    (hfeas : lS ∈ C.feasible) (hu : ∀ᶠ T in Filter.atTop, C.value T id lP ≤ C.value T id lS)
    (hF : WeighedFreedomStrict C I.competent I.lift lS)
    (h1 : ¬ (Contract.VeiledProtects C lP ∧ ¬ Contract.VeiledProtects C lS)) (l : C.Law) :
    X41_4 lS l ↔ l ∈ C.Cascade I t := by
  rw [(SettledFamilies.freedom_settles hJ hx hlift hfeas hu hF).2 h1, Set.mem_singleton_iff]; rfl

def X35_1 {C : Contract W} (lR l : C.Law) : Prop := l = lR

theorem X35_1_iff {lD lR : C.Law} {k tg : W.Being} (h : TaxAdmin.Discretion C lD lR k tg) (hR : lR ∈ C.feasible)
    (hD : lD ∈ C.feasible) {l : C.Law} (hl : l = lR ∨ l = lD) : X35_1 lR l ↔ C.JustifiedWithin {lR, lD} l :=
  (within_pair_iff hR hD h.superior hl).symm

def X36_3 {C : Contract W} (lI l : C.Law) : Prop := l = lI

theorem X36_3_iff (L : Ledger C) {lI lP : C.Law} {pen : C.State → W.Being → ℝ} (h : Contract.Excess L lI lP pen)
    (hpos : ∃ s b, 0 < pen s b) (hI : lI ∈ C.feasible) (hP : lP ∈ C.feasible) {l : C.Law} (hl : l = lI ∨ l = lP) :
    X36_3 lI l ↔ C.JustifiedWithin {lI, lP} l :=
  (within_pair_iff hI hP (h.superior hpos) hl).symm

def X39_3 {C : Contract W} (lC l : C.Law) : Prop := l = lC

theorem X39_3_iff {I : Institutions C} {t : ℝ} {lC lU : C.Law}
    (h2 : stepFreedom C I {l | C.Justified l} = {lC, lU}) (hC : CheckedC C I.holder I.toControl lC)
    (hU : ¬ CheckedC C I.holder I.toControl lU) (l : C.Law) : X39_3 lC l ↔ l ∈ C.Cascade I t := by
  rw [SettledFamilies.checks_settles h2 hC hU, Set.mem_singleton_iff]; rfl

def X39_4 {C : Contract W} (lOpt l : C.Law) : Prop := l = lOpt

theorem X39_4_iff {lOpt lNone : C.Law} (h k : W.Being → ℝ)
    (hw : ∀ s b, C.welfare lOpt s b = C.welfare lNone s b + max (h b - k b) 0) {i : W.Being} (hi : k i < h i)
    (s : C.State) (hOpt : lOpt ∈ C.feasible) (hNone : lNone ∈ C.feasible) {l : C.Law} (hl : l = lOpt ∨ l = lNone) :
    X39_4 lOpt l ↔ C.JustifiedWithin {lOpt, lNone} l :=
  (within_pair_iff hOpt hNone (SettledFamilies.option_superior h k hw hi s hOpt).1 hl).symm

def X43_4 (C : Contract W) : Prop :=
  ∀ l l', l ∈ C.feasible → l' ∈ C.feasible → (∀ s b, C.welfare l' s b = C.welfare l s b) →
    (C.Justified l ↔ C.Justified l')

theorem X43_4_iff : X43_4 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ hl hl' h => International.justified_iff_of_welfare hl hl' h⟩

def CostlierShiftProof (C : Contract W) (l : C.Law) : Prop :=
  ∃ (G : Finset W.Being) (l' : C.Law) (cA cR : ℝ), cR < cA ∧ Contract.SharesGain C G l l' ∧
    (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) ∧
    ∀ s, Contract.total C G l s - (-cA) = Contract.total C G l' s - (-cR)

def X44_2 (C : Contract W) : Prop := ∀ l, C.Justified l → ¬ CostlierShiftProof C l

theorem X44_2_iff [Nonempty C.State] : X44_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ h ⟨_, _, _, _, hc, hS, hout, hacc⟩ =>
    TaxInternational.costlier_rule_not_justified_of_sharesGain hc hS hout hacc h⟩

def DefersAbroad (C : Contract W) (l : C.Law) : Prop :=
  ∃ (G : Finset W.Being) (l' : C.Law) (a₁ a₂ K τ r : ℝ) (n : ℕ), 0 < τ ∧ 0 < r ∧ 0 < n ∧
    Contract.SharesGain C G l l' ∧ (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) ∧
    ∀ s, Contract.total C G l s - TaxInternational.out a₁ a₂ K
        (TaxInternational.kEq a₁ a₂ K (τ - τ / (1 + r) ^ n)) =
      Contract.total C G l' s - TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K 0)

def X45_1 (C : Contract W) : Prop := ∀ l, C.Justified l → ¬ DefersAbroad C l

theorem X45_1_iff [Nonempty C.State] : X45_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ h ⟨_, _, _, _, _, _, _, _, hτ, hr, hn, hS, hout, hacc⟩ =>
    TaxInternational.deferral_not_justified_of_sharesGain hτ hr hn hS hout hacc h⟩
