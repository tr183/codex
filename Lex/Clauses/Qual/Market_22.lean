import Lex.Clauses.Qual.FeaturesMarket
import Lex.Health
import Lex.CostBenefit
import Lex.KillingRegime
import Lex.Step1Veiled
import Lex.CostlyTransfers

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

section M96

variable {W : World} {C : Contract W}

def M96_3 (C : Contract W) : Prop :=
  ∀ x y : W.Being, W.kind x ≠ .animal → W.kind y ≠ .animal → copies x = 1 → copies y = 1 →
    ∀ l₁ l₁' l₂ l₂' : C.Law, (∀ s, C.welfare l₁ s x = C.welfare l₂ s y) →
      (∀ s, C.welfare l₁' s x = C.welfare l₂' s y) →
        ∀ φ, Contract.delta C {x} φ l₁ l₁' = Contract.delta C {y} φ l₂ l₂'

theorem M96_3_iff : M96_3 C ↔ True :=
  iff_true_intro fun _ _ hx hy hcx hcy _ _ _ _ h h' φ => CostBenefit.delta_kind_blind hx hy hcx hcy h h' φ

end M96

section M97

open Step1DefaultsB Suffering

def M97_1 (M : EXData) (I : Institutions (contract M.spec)) (t : ℝ) : Prop :=
  (M.u ≤ M.r → KeptAlone I t true) ∧ (2 * M.r ≤ M.u → KeptAlone I t false)

theorem M97_1_iff (M : EXData) (I : Institutions (contract M.spec)) (t : ℝ) : M97_1 M I t ↔ True :=
  iff_true_intro (M97_1_benefit M I t)

def M97_2 (M : EXData) (t : ℝ) : Prop :=
  Step1Veiled.step6 (contract M.spec) Finset.univ
    (Step1Veiled.CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {true}

theorem M97_2_iff (M : EXData) (hru : M.r < M.u) (h2 : M.u < 2 * M.r) {t : ℝ} (ht0 : t ≤ 0)
    (htu : t ≤ M.g - M.u) : M97_2 M t ↔ True :=
  iff_true_intro (Step1Veiled.ex_band M hru h2 ht0 htu).2

def M97_3 (M : KillingRegime.KR) : Prop := ¬ (contract M.spec).Superior true false

theorem M97_3_iff (M : KillingRegime.KR) (hd : 0 < M.d) : M97_3 M ↔ True :=
  iff_true_intro (M.regime_not_superior hd)

section M97_5

variable {W : World} {C : Contract W}

def M97_5 (lA lB : C.Law) : Prop := C.Superior lA lB ∧ Void lB

theorem M97_5_iff [Nonempty C.State] {lA lB : C.Law} {x y : W.Being} {β : C.State → ℝ} {gA gB : ℝ}
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hgB : 0 ≤ gB) (hg : gB < gA)
    (hAx : ∀ s, C.welfare lA s x = β s + gA) (hAy : ∀ s, C.welfare lA s y = β s)
    (hBx : ∀ s, C.welfare lB s x = β s) (hBy : ∀ s, C.welfare lB s y = β s + gB)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lB s b ≤ C.welfare lA s b) (hf : lA ∈ C.feasible) :
    M97_5 lA lB ↔ True :=
  iff_true_intro ⟨Health.byBenefit_superior hxy hch hgB hg hAx hAy hBx hBy hrest,
    Health.byBenefit_not_justified hxy hch hgB hg hAx hAy hBx hBy hrest hf⟩

end M97_5

def M97_7 (p w k : ℝ) (φ : ℝ → ℝ) : Prop :=
  (1 - p) * φ w + p * φ (w - k) ≤ p * φ w + (1 - p) * φ (w - k)

theorem M97_7_iff {p w k : ℝ} (hp : 1 / 2 ≤ p) (hk : 0 ≤ k) {φ : ℝ → ℝ} (hφ : Monotone φ) : M97_7 p w k φ ↔ True :=
  iff_true_intro (SettledFamilies.majority_default hp hk hφ)

end M97

section M98

variable {W : World} {C : Contract W}

def M98_3 (u : ℝ → ℝ) (w d p : ℝ) : Prop := (1 - p) * u w + p * u (w - d) ≤ u (w - p * d)

theorem M98_3_iff {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) {w d p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    M98_3 u w d p ↔ True :=
  iff_true_intro (Health.compensation_preferred hu hp0 hp1)

def M98_4 (lU lC : C.Law) : Prop := C.Superior lC lU ∧ Void lU

theorem M98_4_iff {k t : W.Being} {lU lC : C.Law} (h : Contract.GuardianCheck C k t lU lC) (hk : W.actor k)
    (hlC : lC ∈ C.feasible) : M98_4 lU lC ↔ True :=
  iff_true_intro ⟨h.superior hk, h.not_justified hk hlC⟩

end M98

section M99

variable {W : World} {C : Contract W}

def M99_1 (k d h n : ℝ) : Prop := ¬ Health.costQuarantine n d < Health.costIsolate 1 k d h

theorem M99_1_iff {k d h n : ℝ} (hkn : k ≤ n) (hd : 0 ≤ d) : M99_1 k d h n ↔ True :=
  iff_true_intro (Health.isolation_of_perfect_test hkn hd)

def M99_4 (l : C.Law) : Prop := Void l

theorem M99_4_iff {G : Finset W.Being} {lam : ℝ} {l l' : C.Law} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s)
    (hgt : ∃ s, lam * lossOf C G l l' s < gainOf C G l l' s) : M99_4 l ↔ True :=
  iff_true_intro (not_justified_of_costly hT hlam hl' hout hcover hgt)

end M99

end Market
end Qual
end Clauses
end Lex
