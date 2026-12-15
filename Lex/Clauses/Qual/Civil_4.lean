import Lex.Clauses.Qual.FeaturesCivil
import Lex.DerivedCivil

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Civil

variable {W : World} {C : Contract W}

section V185_4

def V185_4 (C : Contract W) : Prop :=
  ∀ lN lR lD : C.Law, lR ∈ C.feasible → (∀ s b, C.welfare lR s b = C.welfare lD s b) →
    (∀ s b, C.welfare lN s b ≤ C.welfare lD s b) → (∃ s b, C.welfare lN s b < C.welfare lD s b) → ¬ C.Justified lN

theorem V185_4_iff (C : Contract W) : V185_4 C ↔ True :=
  iff_true_intro fun _ _ _ hRf heq hle hlt => DerivedCivil.foreign_trust_recognized hRf heq hle hlt

def V185_4x (C : Contract W) : Prop :=
  ∀ (lR lS lV : C.Law) (k t : W.Being), Succession.ShieldHarm C k t lS lV → W.actor k → lV ∈ C.feasible →
    (∀ s b, C.welfare lR s b ≤ C.welfare lS s b) → ¬ C.Justified lR

theorem V185_4x_iff (C : Contract W) : V185_4x C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hk hVf hle => DerivedCivil.foreign_shield_not_recognized h hk hVf hle

end V185_4

section V186_1

def V186_1p (C : Contract W) : Prop :=
  ∀ (lS lV : C.Law) (k c : W.Being) (t : C.State → ℝ), k ≠ c → C.chance k = C.chance c →
    (∀ s, C.welfare lV s k = C.welfare lS s k - t s) → (∀ s, C.welfare lV s c = C.welfare lS s c + t s) →
    (∀ s, 0 ≤ t s) → (∀ s, C.welfare lS s c ≤ C.welfare lS s k - t s) →
    (∀ s b, b ≠ k → b ≠ c → C.welfare lS s b ≤ C.welfare lV s b) →
    (∃ s, 0 < t s ∧ C.welfare lS s c + t s ≤ C.welfare lS s k - t s) → lV ∈ C.feasible → ¬ C.Justified lS

theorem V186_1p_iff (C : Contract W) : V186_1p C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hkc hch hk hc ht hmeans hrest hpos hVf =>
    DerivedCivil.spendthrift_pair_not_justified hkc hch hk hc ht hmeans hrest hpos hVf

def V186_1m (C : Contract W) [DecidableEq W.Being] : Prop :=
  ∀ (m : ℕ) (lS lV : C.Law) (k : W.Being) (r : Fin m → W.Being) (τ : Fin m → C.State → ℝ),
    Function.Injective r → (∀ i, r i ≠ k) → (∀ i, C.chance (r i) = C.chance k) →
    (∀ s, C.welfare lV s k = C.welfare lS s k - ∑ j, τ j s) →
    (∀ s i, C.welfare lV s (r i) = C.welfare lS s (r i) + τ i s) → (∀ i s, 0 ≤ τ i s) →
    (∀ s i, C.welfare lS s (r i) + τ i s ≤ C.welfare lS s k - ∑ j, τ j s) →
    (∀ s b, b ≠ k → (∀ i, b ≠ r i) → C.welfare lS s b = C.welfare lV s b) →
    (∃ i s, 0 < τ i s) → lV ∈ C.feasible → ¬ C.Justified lS

theorem V186_1m_iff (C : Contract W) [DecidableEq W.Being] : V186_1m C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hinj hkr hch hk hr hτ hmeans hout hpos hVf =>
    DerivedCivil.spendthrift_many_not_justified hinj hkr hch hk hr hτ hmeans hout hpos hVf

end V186_1

end Civil
end Qual
end Clauses
end Lex
