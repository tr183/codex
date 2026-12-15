import Lex.Treaties

open Finset Filter

namespace Lex
namespace Clauses
namespace Intl

variable {W : World}

def I34 (C : Contract W) : Prop :=
  ∀ (perp victim : W.Being) (lE lV : C.Law) (m : ℝ), Treaties.Defect C perp victim lE lV m → W.actor perp →
    lV ∈ C.feasible → ¬ C.Justified lE

theorem I34_iff (C : Contract W) : I34 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hp hf => h.not_justified hp hf

def I35_1 (C : Contract W) : Prop :=
  ∀ (P : Finset W.Being) (lS lB : C.Law) (c v : C.State → ℝ), Treaties.Breach C P lS lB c v → P.Nonempty →
    (∃ s, v s < c s) → lB ∈ C.feasible → ¬ C.Justified lS

theorem I35_1_iff (C : Contract W) : I35_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hP hc hf => h.not_justified hP hc hf

def I35_3 (v D : ℝ) : Prop := D = v

theorem I35_3_iff (v D : ℝ) : I35_3 v D ↔ ∀ c, Contracts.joint v c D = Contracts.joint v c v :=
  Treaties.damages_unique.symm

def I36_1k (θ d K : ℝ) : Prop := θ * d ≤ K

theorem I36_1k_iff (θ d K : ℝ) : I36_1k θ d K ↔ 0 ≤ -(θ * d) + K := Treaties.rigid_kept_iff.symm

def I36_2 (C : Contract W) : Prop :=
  ∀ (lR lE : C.Law) (high : C.State → Prop) (n : W.Being → ℝ), Treaties.Escape C lR lE high n →
    (∃ s, high s ∧ ∃ b, n b < C.welfare lE s b) → lE ∈ C.feasible → ¬ C.Justified lR

theorem I36_2_iff (C : Contract W) : I36_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hg hf => h.not_justified hg hf

def I37_2 (C : Contract W) : Prop :=
  ∀ (F : Finset W.Being) (lP lW : C.Law) (c v : C.State → ℝ), Treaties.Breach C F lP lW c v → F.Nonempty →
    (∃ s, v s < c s) → lW ∈ C.feasible → C.Superior lW lP ∧ ¬ C.Justified lP

theorem I37_2_iff (C : Contract W) : I37_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hF hc hf => Treaties.perpetual_not_justified h hF hc hf

def I38 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lY lX : C.Law) (y : W.Being), Contract.SharesSure C G lY lX →
    (∀ s b, b ∉ G → C.welfare lY s b ≤ C.welfare lX s b) → y ∈ G →
    ∀ s₁ s₂, C.welfare lY s₁ y ≠ C.welfare lY s₂ y → ¬ C.Justified lY

theorem I38_iff (C : Contract W) : I38 C ↔ True :=
  iff_true_intro fun _ _ _ _ hS hout hy _ _ hrisk =>
    Treaties.change_of_circumstances_of_sharesSure hS hout hy hrisk

def I39_1 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'), R.Progressive → R.Worth →
    C.Superior l' l

theorem I39_1_iff (C : Contract W) : I39_1 C ↔ True :=
  iff_true_intro fun _ _ _ R hp hw => Treaties.tribunal_superior R hp hw

def I39_2 (g h : ℝ) : Prop := ∃ ρ, h ≤ ρ ∧ ρ ≤ g

theorem I39_2_iff (g h : ℝ) : I39_2 g h ↔ h ≤ g := Treaties.purposive_reading

def I39_3 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'),
    holder R.checking = holder R.acting → ¬ C.Superior l' l

theorem I39_3_iff (C : Contract W) : I39_3 C ↔ True :=
  iff_true_intro fun _ _ _ R h => Treaties.self_judging_not_superior R h

def I40_1 (R Tm P δ : ℝ) : Prop := δ * (Tm - P) < Tm - R

theorem I40_1_iff {R Tm P δ : ℝ} (hδ1 : δ < 1) :
    I40_1 R Tm P δ ↔ ¬ (Tm + δ * P / (1 - δ) ≤ R / (1 - δ)) := by
  rw [Treaties.grim_iff hδ1, not_le, I40_1]

def I40_2 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'), R.Progressive → R.Worth →
    C.Superior l' l

theorem I40_2_iff (C : Contract W) : I40_2 C ↔ True :=
  iff_true_intro fun _ _ _ R hp hw => Treaties.second_verifier_superior R hp hw

def I40_3 (C : Contract W) : Prop :=
  ∀ (e : W.Being) (lN lT : C.Law) (nv gv cv : W.Being → ℝ), Contract.Captured C e lN lT nv gv cv →
    (∀ b, ∑ s ∈ C.states, C.prob s * C.welfare lT s b ≤ Contract.mass C * nv b) →
    (∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lT s b < Contract.mass C * nv b) → lN ∈ C.feasible →
    ¬ C.Justified lT

theorem I40_3_iff (C : Contract W) : I40_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ h hle hlt hf => h.not_justified hle hlt hf

def I41_1 (π h k : ℝ) : Prop := k = h / π

theorem I41_1_iff {π h k : ℝ} (hπ : 0 < π) : I41_1 π h k ↔ ∀ g, 0 < g - π * k ↔ h < g :=
  (Treaties.proportionate_unique hπ).symm

def I41_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (H R : Finset W.Being) (lP lT : C.Law) (σ : ℝ),
    (∀ s, ∀ b ∈ H, b ∉ R → C.welfare lP s b = C.welfare lT s b - σ) →
    (∀ s b, (b ∉ H ∨ b ∈ R) → C.welfare lP s b = C.welfare lT s b) → 0 < σ → (∃ b ∈ H, b ∉ R) →
    lT ∈ C.feasible → C.Superior lT lP ∧ ¬ C.Justified lP

theorem I41_2_iff (C : Contract W) [Nonempty C.State] : I41_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hP hs hσ hne hf => Treaties.targeted_countermeasure hP hs hσ hne hf

def I41_3 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lX lK : C.Law), Contract.Harms C k t lX lK → W.actor k → lK ∈ C.feasible →
    C.Superior lK lX ∧ ¬ C.Justified lX

theorem I41_3_iff (C : Contract W) : I41_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hk hf => Treaties.countermeasure_excess h hk hf

def I42_1 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lV lR : C.Law), Contract.Harms C k t lV lR → W.actor k → lR ∈ C.feasible →
    C.Superior lR lV ∧ ¬ C.Justified lV

theorem I42_1_iff (C : Contract W) : I42_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hk hf => Treaties.self_veto h hk hf

def I42_3 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lN lD : C.Law) (κ : ℝ), (∀ s, ∀ b ∈ G, C.welfare lD s b = C.welfare lN s b - κ) →
    (∀ s b, b ∉ G → C.welfare lD s b = C.welfare lN s b) → 0 < κ → G.Nonempty → lN ∈ C.feasible →
    ¬ C.Justified lD

theorem I42_3_iff (C : Contract W) [Nonempty C.State] : I42_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ hD hout hκ hG hf => Treaties.dependent_secretariat hD hout hκ hG hf

def I43_1 (p N H : ℝ) : Prop := p * (N + H) ≤ N

theorem I43_1_iff (p N H : ℝ) : I43_1 p N H ↔ 0 ≤ (1 - p) * N - p * H := Treaties.envoy_sent_iff.symm

def I43_1f (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lF lU : C.Law), Contract.Harms C k t lF lU → W.actor k → lU ∈ C.feasible →
    C.Superior lU lF ∧ ¬ C.Justified lF

theorem I43_1f_iff (C : Contract W) : I43_1f C ↔ True :=
  iff_true_intro fun _ _ _ _ h hk hf => Treaties.functional_immunity h hk hf

def I43_3 : Prop := ∀ g k : ℝ, 0 < g → 0 < International.attackGain 0 g k

theorem I43_3_iff : I43_3 ↔ True := iff_true_intro fun _ _ hg => Treaties.immunity_undeters hg

end Intl
end Clauses
end Lex
