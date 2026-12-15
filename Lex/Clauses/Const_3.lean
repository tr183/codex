import Lex.Majority
import Lex.FoundationAxioms2
import Lex.Representation
import Lex.Checks

open Finset

set_option linter.unusedSectionVars false

namespace Lex
namespace Clauses
namespace Const

section A51

variable {V Λ : Type*} [Fintype V] [Fintype Λ] [DecidableEq Λ]

def C51_2 (ℓ : V → Λ) (s : Λ → ℝ) (w : V → ℝ) : Prop :=
  ∀ v, w v = s (ℓ v) / ((univ.filter fun u => ℓ u = ℓ v).card : ℝ)

theorem C51_2_iff {ℓ : V → Λ} {s : Λ → ℝ} {w : V → ℝ} (hC : FoundationAxioms2.CloneProof ℓ s w)
    (hS : FoundationAxioms2.CopySymmetric ℓ w) : C51_2 ℓ s w ↔ True :=
  ⟨fun _ => trivial, fun _ v => FoundationAxioms2.weight_of_cloneProof ℓ hC hS v⟩

end A51

section A51_5

def C51_5 (p : ℝ) : Prop := 1 / 2 < p

theorem C51_5_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : C51_5 p ↔ StrictMono (Majority.jury p) := by
  constructor
  · intro h; exact Majority.jury_strictMono h h1
  · intro hm
    by_contra hp
    unfold C51_5 at hp
    push_neg at hp
    rcases lt_or_eq_of_le hp with hlt | heq
    · have a := hm (show (0 : ℕ) < 1 by norm_num)
      have b := Majority.jury_strictAnti h0 hlt (show (0 : ℕ) < 1 by norm_num)
      linarith
    · have a := hm (show (0 : ℕ) < 1 by norm_num)
      have e := Majority.jury_succ_sub p 0
      rw [heq] at e a
      norm_num at e
      linarith

end A51_5

section A54

def C54_3 {τ : Type*} [Fintype τ] (ν : τ → ℝ) : Prop := ∀ l, ν l = 1 / Fintype.card τ

theorem C54_3_iff {τ : Type*} [Fintype τ] [DecidableEq τ] (ν : τ → ℝ) (hsum : ∑ l, ν l = 1) :
    C54_3 ν ↔ ∀ (σ : Equiv.Perm τ) (l : τ), ν (σ l) = ν l := by
  constructor
  · intro h σ l; rw [h, h]
  · intro hν l; exact FoundationAxioms.fair_draw_perm ν hν hsum l

end A54

section A59

open Filter

variable {W : World} {C : Contract W}

def C59_2 (C : Contract W) (P : W.Being → Prop) (g L : ℝ) : Prop :=
  ∀ᶠ T in atTop, g * Representation.wIn C P T ≤ L * Representation.wOut C P T

theorem C59_2_iff [Nonempty C.State] {P : W.Being → Prop} {l l' : C.Law} {a c g L : ℝ}
    (h : Representation.TwoGroup C P l l' a c g L) (hQ : ∃ b, ¬ P b) : C59_2 C P g L ↔ C.Superior l' l :=
  (h.superior_iff hQ).symm

end A59

section A67

variable {W : World} {C : Contract W} {holder : C.Office → W.Being} {l l' : C.Law}

def C67_2 (R : Checks.Remedy C holder l l') (κ : W.Being → ℝ) : Prop :=
  ∑ b ∈ R.affected, C.chance b * κ b <
    Checks.badChance C (holder R.acting) * (1 - Checks.badChance C (holder R.acting)) * R.harmMass

theorem C67_2_iff (hE : C.EqualBadChance) (R : Checks.Remedy C holder l l') (ha : W.actor (holder R.acting))
    (hc : W.actor (holder R.checking)) (hind : Checks.Independent C (holder R.acting) (holder R.checking))
    (κ : W.Being → ℝ) (hκ : ∀ s b, R.cost s b = κ b) : C67_2 R κ ↔ R.Worth :=
  (R.worth_iff_indep hE ha hc hind κ hκ).symm

end A67

end Const
end Clauses
end Lex
