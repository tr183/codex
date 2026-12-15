import Lex.Clauses.Qual.FeaturesTax
import Lex.Tax
import Lex.BasicIncome
import Lex.TaxFinance
import Lex.SettledFamilies
import Lex.Step1DefaultsB

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Tax

open Contract

variable {W : World} {C : Contract W}

section X5

open Lex.Tax

def X5_2 (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (vL vH : ℝ → ℝ) (E : ℝ)
    (alloc : C.Law → Alloc) (yHs : ℝ) : Prop :=
  ∀ l, C.Justified l → Admissible vL vH (wt C G ty false) (wt C G ty true) E (alloc l) → (alloc l).yH = yHs

theorem X5_2_iff [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool} {vL vH : ℝ → ℝ} {E : ℝ}
    {alloc : C.Law → Alloc} {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH E alloc) (hS : Screening vL vH yLs yHs) :
    X5_2 C G ty vL vH E alloc yHs ↔ True :=
  ⟨fun _ => trivial, fun _ _ h hA => (Justified.mirrlees hT hS h hA).1⟩

def X5_3 (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (vL vH : ℝ → ℝ) (E : ℝ)
    (alloc : C.Law → Alloc) : Prop :=
  ∀ l, C.Justified l → Admissible vL vH (wt C G ty false) (wt C G ty true) E (alloc l) →
    UH vH (alloc l) - UL vL (alloc l) = D vL vH (alloc l).yL

theorem X5_3_iff [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool} {vL vH : ℝ → ℝ} {E : ℝ}
    {alloc : C.Law → Alloc} {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH E alloc) (hS : Screening vL vH yLs yHs) :
    X5_3 C G ty vL vH E alloc ↔ True :=
  ⟨fun _ => trivial, fun _ _ h hA => (Justified.mirrlees hT hS h hA).2.1⟩

def X5_4 (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (vL vH : ℝ → ℝ) (alloc : C.Law → Alloc) :
    Prop :=
  ∀ l, C.Justified l → Admissible vL vH (wt C G ty false) (wt C G ty true) 0 (alloc l) →
    (alloc l).yL < (alloc l).cL ∧ (alloc l).cH < (alloc l).yH

theorem X5_4_iff [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool} {vL vH : ℝ → ℝ}
    {alloc : C.Law → Alloc} {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH 0 alloc) (hS : Screening vL vH yLs yHs)
    (hne : yLs ≠ yHs) : X5_4 C G ty vL vH alloc ↔ True :=
  ⟨fun _ => trivial, fun _ _ h hA =>
    ⟨(Justified.redistributes hT hS hne h hA).1, (Justified.redistributes hT hS hne h hA).2.1⟩⟩

def X5_5 (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (vL vH : ℝ → ℝ) (E : ℝ)
    (alloc : C.Law → Alloc) (yHs : ℝ) : Prop :=
  ∀ l, C.Justified l → Admissible vL vH (wt C G ty false) (wt C G ty true) E (alloc l) → (alloc l).yL ≠ yHs

theorem X5_5_iff [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool} {vL vH : ℝ → ℝ} {E : ℝ}
    {alloc : C.Law → Alloc} {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH E alloc) (hS : Screening vL vH yLs yHs)
    (hne : yLs ≠ yHs) : X5_5 C G ty vL vH E alloc yHs ↔ True :=
  ⟨fun _ => trivial, fun _ _ h hA => (Justified.mirrlees hT hS h hA).2.2.2 hne⟩

def X6_1 (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (vL vH : ℝ → ℝ) (E : ℝ)
    (alloc : C.Law → Alloc) (yLs yHs : ℝ) : Prop :=
  ∀ l, C.Justified l → Admissible vL vH (wt C G ty false) (wt C G ty true) E (alloc l) →
    (alloc l).yL ≤ yLs ∧ ∀ y', 0 ≤ y' → y' ≤ yHs → D vL vH (alloc l).yL ≤ D vL vH y' →
      wt C G ty false * (y' - vL y') - wt C G ty true * D vL vH y' ≤
        wt C G ty false * ((alloc l).yL - vL (alloc l).yL) - wt C G ty true * D vL vH (alloc l).yL

theorem X6_1_iff [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool} {vL vH : ℝ → ℝ} {E : ℝ}
    {alloc : C.Law → Alloc} {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH E alloc) (hS : Screening vL vH yLs yHs) :
    X6_1 C G ty vL vH E alloc yLs yHs ↔ True :=
  ⟨fun _ => trivial, fun _ _ h hA => Justified.bottom_band hT hS h hA⟩

end X5

section Deprivation

open Lex.Step1DefaultsB

def SettledAtStep1 (C : Contract W) (lM lU : C.Law) : Prop :=
  {l | C.Justified l} = {lM, lU} ∧ (∀ k ∈ C.feasible, k = lU ∨ k = lM) ∧ lU ∈ C.feasible ∧ lM ∈ C.feasible ∧
    ∃ (σ : ℝ → ℝ) (θ : ℝ), Antitone σ ∧ (∀ w, θ ≤ w → σ w = 0) ∧
      (∀ s b, C.suffering lU s b = σ (C.welfare lU s b)) ∧ (∀ s b, C.suffering lM s b = σ (C.welfare lM s b)) ∧
      (∀ s b, C.welfare lM s b < C.welfare lU s b → θ ≤ C.welfare lM s b) ∧
      ∃ (s : C.State) (x : W.Being), C.suffering lM s x < C.suffering lU s x ∧ ¬ C.consents lU s x ∧
        C.expWelfare lU x < C.expWelfare lM x

theorem cascade_eq_of_settled {I : Institutions C} {t : ℝ} {lM lU : C.Law} (h : SettledAtStep1 C lM lU) :
    C.Cascade I t = {lM} := by
  obtain ⟨hJ, hf, hU, hM, σ, θ, hσ, hθ, hsU, hsM, hsafe, s, x, hs, hc, hw⟩ := h
  exact X_deprivation hJ hf hU hM hσ hθ hsU hsM hsafe hs hc hw

def X6_4 {C : Contract W} (lM l : C.Law) : Prop := l = lM

theorem X6_4_iff {I : Institutions C} {t : ℝ} {lM lU : C.Law} (h : SettledAtStep1 C lM lU) (l : C.Law) :
    X6_4 lM l ↔ l ∈ C.Cascade I t := by
  rw [cascade_eq_of_settled h, Set.mem_singleton_iff]
  rfl

def X48_1 {C : Contract W} (lM l : C.Law) : Prop := l = lM

theorem X48_1_iff {I : Institutions C} {t : ℝ} {lM lU : C.Law} (h : SettledAtStep1 C lM lU) (l : C.Law) :
    X48_1 lM l ↔ l ∈ C.Cascade I t := by
  rw [cascade_eq_of_settled h, Set.mem_singleton_iff]
  rfl

def X49_3 {C : Contract W} (lM l : C.Law) : Prop := l = lM

theorem X49_3_iff {I : Institutions C} {t : ℝ} {lM lU : C.Law} (h : SettledAtStep1 C lM lU) (l : C.Law) :
    X49_3 lM l ↔ l ∈ C.Cascade I t := by
  rw [cascade_eq_of_settled h, Set.mem_singleton_iff]
  rfl

end Deprivation

section X48

open Lex.BasicIncome

def X48_3 : Prop :=
  ∀ g t e Δ : ℝ, ubiNet g t e = nitNet g t e ∧
    nitNet g t (e + Δ) - nitNet g t e = (1 - t) * Δ ∧ ubiNet g t (e + Δ) - ubiNet g t e = (1 - t) * Δ

theorem X48_3_iff : X48_3 ↔ True :=
  ⟨fun _ => trivial, fun _ g t e Δ => ⟨ubi_eq_nit g t e, ubi_marginal g t e Δ, by unfold ubiNet; ring⟩⟩

end X48

section X50

open Lex.BasicIncome

def DividendBeforeNeeds (C : Contract W) (G : Finset W.Being) (lD : C.Law) : Prop :=
  ∃ (l0 : C.Law) (X R D D' : ℝ), Contract.SharesGain C G lD l0 ∧
    (∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare l0 s b) ∧
    (∀ s, Contract.total C G lD s + divBurden X R D' = Contract.total C G l0 s + divBurden X R D) ∧
    D < D' ∧ 0 < R - X + D'

def X50_1 (C : Contract W) (G : Finset W.Being) : Prop :=
  ∀ l, C.Justified l → ¬ DividendBeforeNeeds C G l

theorem X50_1_iff [Nonempty C.State] {G : Finset W.Being} : X50_1 C G ↔ True :=
  ⟨fun _ => trivial, fun _ _ h ⟨_, _, _, _, _, hS, hout, hacc, hD, hpos⟩ =>
    dividend_before_needs_not_justified_of_sharesGain hS hout hacc hD hpos h⟩

def X50_3 (m c : ℝ) (U : ℝ × ℝ → ℝ) (qC : ℝ × ℝ) : Prop :=
  ∀ q ∈ SocialInsurance.kindSet m c, U q ≤ U qC

theorem X50_3_iff {m c : ℝ} (hc : 0 ≤ c) {U : ℝ × ℝ → ℝ} {qC : ℝ × ℝ}
    (hbest : ∀ q ∈ SocialInsurance.cashSet m c, U q ≤ U qC) : X50_3 m c U qC ↔ True :=
  ⟨fun _ => trivial, fun _ _ hq => dividend_ge_kind hc hbest hq⟩

end X50

def X7_2 {C : Contract W} (L : ℝ → C.Law) : Prop := C.JustifiedWithin (Set.range L) (L 0)

theorem X7_2_iff {L : ℝ → C.Law} (hf : L 0 ∈ C.feasible)
    (hsym : ∀ τ T φ, C.value T φ (L (-τ)) = C.value T φ (L τ))
    (hmid : ∀ τ s b, (C.welfare (L τ) s b + C.welfare (L (-τ)) s b) / 2 ≤ C.welfare (L 0) s b) :
    X7_2 L ↔ True :=
  ⟨fun _ => trivial, fun _ => kept_of_prefers L hf fun τ => SettledFamilies.symmetric_zero L (hsym τ) (hmid τ)⟩

section X53

open Lex.TaxFinance

def CostlyStructuring (C : Contract W) (G : Finset W.Being) (l : C.Law) : Prop :=
  ∃ (l' : C.Law) (S k : ℝ), 0 < k ∧ l' ∈ C.feasible ∧ (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) ∧
    ∀ s, total C G l s - (S - k) = total C G l' s - S

def X53_1 (C : Contract W) (G : Finset W.Being) : Prop :=
  ∀ l, C.Justified l → ¬ CostlyStructuring C G l

theorem X53_1_iff [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G) : X53_1 C G ↔ True :=
  ⟨fun _ => trivial, fun _ _ h ⟨_, _, _, hk, hl', hout, hacc⟩ =>
    Justified.no_costly_structuring hTr hk hl' hout hacc h⟩

end X53

end Tax
end Qual
end Clauses
end Lex
