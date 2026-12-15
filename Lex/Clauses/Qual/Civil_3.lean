import Lex.Clauses.Qual.FeaturesCivil
import Lex.Succession
import Lex.Lineages
import Lex.CivilGapsII

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Civil

variable {W : World} {C : Contract W}

section V182

open Succession

def V182_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ {ι α : Type} [DecidableEq α] (G : Finset W.Being) (D : Finset ι) (wish : ι → α) (k : ℝ), 0 < k →
    ∀ (lDef : α → C.Law) (d d' : α), Contract.SharesGain C G (lDef d') (lDef d) → ∀ κ : C.State → ℝ,
    (∀ x s, Contract.total C G (lDef x) s = κ s - defaultCost D wish k x) →
    (∀ s b, b ∉ G → C.welfare (lDef d') s b ≤ C.welfare (lDef d) s b) →
    followers D wish d' < followers D wish d → ¬ C.Justified (lDef d')

theorem V182_2_iff (C : Contract W) [Nonempty C.State] : V182_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ hk _ _ _ hS _ htot hout hfew =>
    minority_default_not_justified_of_sharesGain hk hS htot hout hfew

theorem V182_2_line {ι α : Type*} [DecidableEq α] {D : Finset ι} {wish : ι → α} {k : ℝ} (hk : 0 < k) {d d' : α} :
    defaultCost D wish k d < defaultCost D wish k d' ↔ followers D wish d' < followers D wish d :=
  defaultCost_lt_iff hk

end V182

section V183

open Succession

def V183_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lN lF : C.Law) (κ : C.State → ℝ) (d : ℝ), ForcedShare C G lN lF κ d →
    Contract.SharesGain C G lF lN → ¬ C.Justified lF

theorem V183_2_iff (C : Contract W) [Nonempty C.State] : V183_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hS => h.not_justified_of_sharesGain hS

theorem V183_2_avoid {f E a : ℝ} : (1 - f) * E < E - a ↔ a < f * E := avoids_iff

def V183_3 (C : Contract W) : Prop :=
  ∀ (lN lS : C.Law) (p c : W.Being) (t : C.State → ℝ), p ≠ c → C.chance p = C.chance c →
    (∀ s, C.welfare lS s p = C.welfare lN s p - t s) → (∀ s, C.welfare lS s c = C.welfare lN s c + t s) →
    (∀ s, 0 ≤ t s) → (∀ s, C.welfare lN s c ≤ C.welfare lN s p - t s) →
    (∀ s b, b ≠ p → b ≠ c → C.welfare lN s b ≤ C.welfare lS s b) →
    (∃ s, 0 < t s ∧ C.welfare lN s c + t s ≤ C.welfare lN s p - t s) → C.Superior lS lN

theorem V183_3_iff (C : Contract W) : V183_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hpc hch hp hc ht hmeans hrest hneed =>
    maintenance_superior hpc hch hp hc ht hmeans hrest hneed

def V183_5 (m n : ℝ) : Prop := m = min m n + (m - min m n) ∧ 0 ≤ m - min m n

theorem V183_5_iff (m n : ℝ) : V183_5 m n ↔ True := iff_true_intro (maintenance_beyond_need m n)

end V183

section V184

open Succession

def V184_2 : Prop := ∀ e v : ℝ, e < 1 → 0 < v → e * v < v

theorem V184_2_iff : V184_2 ↔ True := iff_true_intro fun _ _ he hv => dispensing_beats_voiding he hv

theorem V184_1_test {k q D π F : ℝ} : k < q * D + π * F ↔ 0 < q * D + π * F - k := formality_pays_iff

end V184

section V185

open Succession

def V185_1 (rM rB φ : ℝ) : Prop := 1 + rB < 1 + rM - φ

theorem V185_1_iff {rM rB φ : ℝ} : V185_1 rM rB φ ↔ φ < rM - rB := trust_pays_iff

def V185_2 (g q f D : ℝ) : Prop :=
  ∀ x, 0 ≤ x → x ≤ D → Corporations.divert g q f x ≤ Corporations.divert g q f 0

theorem V185_2_iff {g q f D : ℝ} (hD : 0 < D) : V185_2 g q f D ↔ g ≤ q * (1 + f) := trustee_deterred_iff hD

def V185_3 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lU lC : C.Law), Contract.GuardianCheck C k t lU lC → W.actor k → C.Superior lC lU

theorem V185_3_iff (C : Contract W) : V185_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hk => trustee_check_superior h hk

end V185

section V186

open Succession

def V186_1 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lS lV : C.Law), ShieldHarm C k t lS lV → W.actor k → lV ∈ C.feasible → ¬ C.Justified lS

theorem V186_1_iff (C : Contract W) : V186_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hk hV => h.not_justified hk hV

def V186_2 (A D t : ℝ) : Prop := min (A - t + 0) D < min A D

theorem V186_2_iff {A D t : ℝ} : V186_2 A D t ↔ 0 < t ∧ A - t < D := CivilGapsII.selfSettled_harm_iff

end V186

section V187

open Succession

def V187_1 (C : Contract W) : Prop :=
  ∀ (b : W.Being) (l l' : C.Law) (m : C.State → ℝ), (∀ s c, W.lineage c = W.lineage b → C.welfare l' s c = m s) →
    (∀ s, ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset, C.welfare l s c ≤ copies b * m s) →
    (∀ s c, W.lineage c ≠ W.lineage b → C.welfare l s c = C.welfare l' s c) →
    (∃ s₀ c₀, W.lineage c₀ = W.lineage b ∧ C.welfare l s₀ c₀ < m s₀) → C.Superior l' l

theorem V187_1_iff (C : Contract W) : V187_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ heq hmean hout hstrict => Lineages.fork_equal_shares heq hmean hout hstrict

def V187_3f : Prop := ∀ {κ : Type} (s : Finset κ) (τ : ℝ) (w : κ → ℝ), ∑ i ∈ s, τ * w i = τ * ∑ i ∈ s, w i

theorem V187_3f_iff : V187_3f ↔ True := iff_true_intro fun s τ w => split_invariant s τ w

def V187_3e : Prop := ∀ (τ e : ℝ) (k : ℕ), 0 < τ → 0 < e → 2 ≤ k → 0 < τ * ((k : ℝ) - 1) * e

theorem V187_3e_iff : V187_3e ↔ True := iff_true_intro fun _ _ _ hτ he hk => per_copy_exemption_pos hτ he hk

end V187

end Civil
end Qual
end Clauses
end Lex
