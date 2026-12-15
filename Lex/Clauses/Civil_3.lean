import Lex.Clauses.Civil_2
import Lex.Contracts
import Lex.ContractsII
import Lex.Obligations
import Lex.Corporations
import Lex.Torts

open Finset Set

namespace Lex
namespace Clauses
namespace Civil

section V21b

variable {W : World} {C : Contract W}

def V21_2 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (lP lM : C.Law) (h : W.Being), lM ∈ C.feasible → D.Only lP lM h →
    (∀ s, C.welfare lP s h ≤ C.welfare lM s h) → (∃ s, C.welfare lP s h < C.welfare lM s h) → ¬ C.Justified lP

theorem V21_2_iff (C : Contract W) : V21_2 C ↔ True :=
  iff_true_intro fun D _ _ _ hM hO hle hlt => Succession.lapsed_condition_not_justified D hM hO hle hlt

end V21b

section V27

variable {W : World} {C : Contract W}

def V27_1 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (P : Finset W.Being) (l l' : C.Law), Contract.Harmless C D P l l' → l' ∈ C.feasible →
    ¬ C.Justified l

theorem V27_1_iff (C : Contract W) : V27_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hl' => h.not_justified hl'

def V27_2 : Prop :=
  ∀ v p c D μ : ℝ, c + μ < D → p < v → ∀ t q : Bool, Contracts.SPE v p c D μ t q ↔ t = true ∧ q = true

theorem V27_2_iff : V27_2 ↔ True := iff_true_intro fun _ _ _ _ _ hD hv t q => Contracts.spe_enforced hD hv t q

end V27

section V28

open ContractsII

def V28_1 (ρ d q K : ℝ) : Prop := ¬ (2 * ρ * d < q * K)

theorem V28_1_iff (ρ d q K : ℝ) : V28_1 ρ d q K ↔ mailboxCost ρ d q K ≤ receiptCost ρ d := by
  rw [mailbox_le_iff, V28_1, not_lt]

def V28_2 : Prop :=
  ∀ k k' q L η η' : ℝ, k ≤ k' → η ≤ η' → 0 ≤ q * L → Torts.bearerCost k q L η ≤ Torts.bearerCost k' q L η'

theorem V28_2_iff : V28_2 ↔ True := iff_true_intro fun _ _ _ _ _ _ hk hη hqL => Torts.bearerCost_le hk hη hqL

end V28

section V30

variable {W : World} {C : Contract W}

def V30_2 : Prop :=
  ∀ kP kT q L η : ℝ, 0 ≤ q * L →
    Torts.bearerCost (min kP kT) q L η ≤ Torts.bearerCost kP q L η ∧
      Torts.bearerCost (min kP kT) q L η ≤ Torts.bearerCost kT q L η

theorem V30_2_iff : V30_2 ↔ True := iff_true_intro fun _ _ _ _ _ hqL => Obligations.cheaper_avoider hqL

def V30_c (C : Contract W) [DecidableEq W.Being] : Prop :=
  ∀ (x y : W.Being) (lE lB : C.Law) (κ : C.State → ℝ) (cE cB : ℝ),
    Contract.JointCost C x y lE lB κ (fun _ => cE) (fun _ => cB) → x ≠ y → Contract.SharesGain C {x, y} lE lB →
    cB < cE → C.State → ¬ C.Justified lE

theorem V30_c_iff (C : Contract W) [DecidableEq W.Being] : V30_c C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ h hxy hS hlt s₀ =>
    Obligations.cheaper_bearer_not_justified_of_sharesGain h hxy hS hlt s₀

def V31_1 : Prop := ∀ m E : ℝ, Obligations.tpExpect m E E = E

theorem V31_1_iff : V31_1 ↔ True := iff_true_intro Obligations.expectation_whole

def V33 (C : Contract W) [DecidableEq W.Being] : Prop := V30_c C

theorem V33_iff (C : Contract W) [DecidableEq W.Being] : V33 C ↔ True := V30_c_iff C

end V30

section V32

def V32_2 (g q f : ℝ) : Prop := g ≤ q * (1 + f)

theorem V32_2_iff {D : ℝ} (hD : 0 < D) (g q f : ℝ) :
    V32_2 g q f ↔ ∀ d, 0 ≤ d → d ≤ D → Corporations.divert g q f d ≤ Corporations.divert g q f 0 :=
  (Obligations.fiduciary_deterred_iff hD).symm

def V32_r (g q f : ℝ) : Prop := g / q - 1 ≤ f

theorem V32_r_iff {D q : ℝ} (hD : 0 < D) (hq : 0 < q) (g f : ℝ) :
    V32_r g q f ↔ ∀ d, 0 ≤ d → d ≤ D → Corporations.divert g q f d ≤ Corporations.divert g q f 0 := by
  rw [Obligations.fiduciary_deterred_iff hD, V32_r, Obligations.least_fine_iff hq]

def V32_rb (g μ q f : ℝ) : Prop := (g + μ) / q - 1 ≤ f

theorem V32_rb_iff {D q : ℝ} (hD : 0 < D) (hq : 0 < q) (g μ f : ℝ) :
    V32_rb g μ q f ↔
      ∀ d, 0 ≤ d → d ≤ D → Corporations.divert (g + μ) q f d ≤ Corporations.divert (g + μ) q f 0 := by
  rw [Obligations.fiduciary_deterred_iff hD, V32_rb, Obligations.least_fine_iff hq]

end V32

section V34

variable {W : World} {C : Contract W}

def V34_2 (C : Contract W) : Prop :=
  ∀ (a₁ a₂ x y : W.Being) (lI lC : C.Law) (t : C.State → ℝ), Obligations.BothSides C a₁ a₂ x y lI lC t → x ≠ y →
    C.chance x = C.chance y → Corporations.LineageControl C → W.lineage a₁ = W.lineage a₂ → W.actor a₁ →
    lC ∈ C.feasible → ¬ C.Justified lI

theorem V34_2_iff (C : Contract W) : V34_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ h hxy hch hL hlin ha hf => h.copies_not_justified hxy hch hL hlin ha hf

end V34

section V35

open Contracts

def V35_1 (v D : ℝ) : Prop := D = v

theorem V35_1_iff (v D : ℝ) : V35_1 v D ↔ ∀ c, joint v c D = joint v c v := expectation_unique.symm

def V35_2 : Prop := ∀ v c : ℝ, v < c → v - c < joint v c v

theorem V35_2_iff : V35_2 ↔ True := iff_true_intro fun _ _ h => specific_fails h

def V35_3 : Prop :=
  (∀ v p r : ℝ, p + r < v → ∃ c, p + r < c ∧ c < v ∧ joint v c (p + r) < joint v c v) ∧
  ∀ v : ℝ, 0 < v → ∃ c, 0 < c ∧ c < v ∧ joint v c 0 < joint v c v

theorem V35_3_iff : V35_3 ↔ True :=
  iff_true_intro ⟨fun _ _ _ h => reliance_fails h, fun _ hv => no_damages_fails hv⟩

end V35

section V36

open Contracts

def V36_1 (S v D : ℝ) : Prop := D = min S v

def V36_1_fix (v D : ℝ) : Prop := D = v

theorem V36_1_fix_iff (v D : ℝ) : V36_1_fix v D ↔ ∀ c, joint v c D = joint v c v := expectation_unique.symm

theorem V36_1_gap (S v : ℝ) : (∀ c, joint v c (min S v) = joint v c v) ↔ v ≤ S := by
  rw [expectation_unique]
  constructor
  · intro h; by_contra hS; push Not at hS; rw [min_eq_left hS.le] at h; linarith
  · intro h; exact min_eq_right h

end V36

end Civil
end Clauses
end Lex
