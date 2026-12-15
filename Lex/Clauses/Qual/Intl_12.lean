import Lex.HumanRights
import Lex.DueProcess
import Lex.Courts
import Lex.IntlGaps2

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Intl

open Contract

section I47

open Classical

variable {W : World}

def I47_2 (C : Contract W) : Prop :=
  ∀ (lD lR : C.Law) (o d : W.Being) (E : C.State → Prop) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ),
    Derogation C lD lR o d E G A hon → BadTogether C o d → (∀ s, ¬ C.bad s o → 0 ≤ hon s) →
    ∀ lo hi : ℝ, Banded C lD lR lo hi → lo < hi → honestTotal C o hon < pBad C o * A → C.Superior lR lD

theorem I47_2_iff (C : Contract W) : I47_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hD h hpos _ _ hB hlh hlt => hD.rule_superior_of_standard h hpos hB hlh hlt

def I47_3r (C : Contract W) : Prop :=
  ∀ (S : DueProcess.Sanctions C), DueProcess.Announced S → DueProcess.CostOnly S → ∀ l : C.Law,
    S.Retroactive l → C.Superior (S.prosp l) l

theorem I47_3r_iff (C : Contract W) : I47_3r C ↔ True :=
  iff_true_intro fun _ hA hC _ hr => DueProcess.prosp_superior hA hC hr

def I47_3p (C : Contract W) : Prop :=
  ∀ (l : C.Law) (b : W.Being) (T : ℕ) (φ : ℝ → ℝ),
    0 < C.chance b ∧ C.value T φ l = ∑ c ∈ W.upto T, C.chance c * Contract.expect C φ l c

theorem I47_3p_iff (C : Contract W) : I47_3p C ↔ True :=
  iff_true_intro fun l b T φ => HumanRights.standing_everywhere l b T φ

def I47_4 (C : Contract W) : Prop :=
  ∀ (lD lR : C.Law) (o d : W.Being) (E : C.State → Prop) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ),
    Derogation C lD lR o d E G A hon → BadTogether C o d → ∀ lo hi : ℝ, Banded C lD lR lo hi → lo < hi →
    ∀ hh : ℝ, (∀ s, ¬ C.bad s o → (if E s then hon s else 0) ≤ hh) → 0 ≤ hh → 0 < A →
      hh / (hh + A) < pBad C o / mass C → C.Superior lR lD

theorem I47_4_iff (C : Contract W) : I47_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hD h _ _ hB hlh _ hle h0 hA hp =>
    hD.rule_superior_above_bound h hB hlh hle h0 hA hp

end I47

section I48

variable {W : World}

def I48_2 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Transfer C l l'), R.Progressive → R.levy ≤ R.relief → 0 < R.relief →
    C.Superior l' l

theorem I48_2_iff (C : Contract W) : I48_2 C ↔ True :=
  iff_true_intro fun _ _ R hp h hr => Courts.public_counsel_superior R hp h hr

end I48

section I49

variable {W : World}

def I49_2 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law), l' ∈ C.feasible → ∀ (s : C.State) (b : W.Being), C.suffering l' s b < C.suffering l s b →
    ¬ C.consents l s b → C.expWelfare l b < C.expWelfare l' b →
    (∀ b', Contract.expSuffering C l' b' < Contract.expSuffering C l b) → ¬ ProtectsExAnte C l

theorem I49_2_iff (C : Contract W) : I49_2 C ↔ True :=
  iff_true_intro fun _ _ hl' _ _ hless hnc hexp hno => HumanRights.return_fails_step0 hl' hless hnc hexp hno

def I49_3 (C : Contract W) : Prop :=
  ∀ (lX lD lB : C.Law), lB ∈ C.feasible → C.Superior lB lD → (∀ s b, C.welfare lX s b ≤ C.welfare lD s b) →
    ¬ C.Justified lX

theorem I49_3_iff (C : Contract W) : I49_3 C ↔ True :=
  iff_true_intro fun _ _ _ hB hsup hle => C.through_another_le hB hsup hle

def I49_6q (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (l l' : C.Law) (κ0 : C.State → ℝ) (cFixed cMarket : ℝ), Contract.SharesGain C G l l' →
    (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) → (∀ s, total C G l s = κ0 s - cFixed) →
    (∀ s, total C G l' s = κ0 s - cMarket) → cMarket < cFixed → ¬ C.Justified l

theorem I49_6q_iff (C : Contract W) [Nonempty C.State] : I49_6q C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hS hout hl hl' hlt =>
    HumanRights.quotas_not_justified_of_sharesGain hS hout hl hl' hlt

end I49

def I49_6c : Prop :=
  ∀ (R I : Type) [Fintype R] [Fintype I] [DecidableEq I] (v : R → I → ℝ) (K : I → ℕ → ℝ) (p : I → ℝ) (d : R → I),
    (∀ r i, v r i - p i ≤ v r (d r) - p (d r)) →
    (∀ i (n : ℕ), p i * n - K i n ≤ p i * IntlGaps2.load d i - K i (IntlGaps2.load d i)) →
    ∀ d' : R → I, IntlGaps2.surplus v K d' ≤ IntlGaps2.surplus v K d

theorem I49_6c_iff : I49_6c ↔ True :=
  iff_true_intro fun _ _ _ _ _ v K p d hch hsu d' => IntlGaps2.choice_market_efficient v K p d hch hsu d'

end Intl
end Qual
end Clauses
end Lex
