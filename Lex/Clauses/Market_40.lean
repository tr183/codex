import Lex.Bottlenecks
import Lex.PremiseBreakpointsII
import Lex.NationalSecurity
import Lex.TermsEmergencies
import Lex.Policing
import Lex.Evidence

open Finset Filter

namespace Lex
namespace Clauses
namespace Market

def M36_2 {ι : Type*} [DecidableEq ι] (U : Finset ι) (c h : ι → ℝ) (p : ℝ) : Prop :=
  ∀ S : Finset ι, Bottlenecks.ctrlLoss U (U.filter fun u => c u < p * h u) c h p ≤ Bottlenecks.ctrlLoss U S c h p

theorem M36_2_iff {ι : Type*} [DecidableEq ι] (U : Finset ι) (c h : ι → ℝ) (p : ℝ) : M36_2 U c h p ↔ True :=
  iff_true_intro fun S => Bottlenecks.best_by_capability U S c h p

def M37_1 (p a c k k' : ℝ) : Prop := PremiseBreakpointsII.expHarm p a c k' < PremiseBreakpointsII.expHarm p a c k

theorem M37_1_iff {p a c k k' : ℝ} (hp : 0 < p) (hk : 0 < k) (hkk : k < k') : M37_1 p a c k k' ↔ 0 < c :=
  PremiseBreakpointsII.spread_lowers_iff hp hk hkk

def M133_2 {ι : Type*} (I : Finset ι) (g h : ι → ℝ) : Prop :=
  ∀ A ⊆ I, ∑ i ∈ A, (g i - h i) ≤ ∑ i ∈ I.filter (fun i => ¬ g i < h i), (g i - h i)

theorem M133_2_iff {ι : Type*} (I : Finset ι) (g h : ι → ℝ) : M133_2 I g h ↔ True := by
  refine iff_true_intro fun A hA => ?_
  have e : I.filter (fun i => ¬ g i < h i) = I.filter (fun i => 0 ≤ g i - h i) :=
    Finset.filter_congr fun i _ => by rw [not_lt, sub_nonneg]
  rw [e]
  exact Lex.threshold_optimal I A hA (fun i => g i - h i)

section M134

variable {W : World} {C : Contract W}

def M134_1 (R : TermsEmergencies.Renewal C) : Prop := C.Superior R.renewed R.solo

theorem M134_1_iff (hE : C.EqualBadChance) (R : TermsEmergencies.Renewal C) : M134_1 R ↔ R.G ≤ R.H :=
  R.superior_iff hE

end M134

def M134_2 (q ρ t A : ℝ) : Prop := q * (ρ * t * A) < q * A

theorem M134_2_iff {q ρ t A : ℝ} (hq : 0 < q) (hA : 0 < A) : M134_2 q ρ t A ↔ ρ * t < 1 := by
  refine ⟨fun h => ?_, fun h => NationalSecurity.freeze_lt_confiscation hq hA h⟩
  unfold M134_2 at h
  by_contra hc
  have : q * A ≤ q * (ρ * t * A) := by nlinarith [mul_pos hq hA]
  linarith

def M70_1 (r f fR : ℝ) : Prop := ∀ g, r * fR < g → r * f < g

theorem M70_1_iff {r f fR : ℝ} (hr : 0 < r) : M70_1 r f fR ↔ f ≤ fR := by
  refine ⟨fun h => ?_, fun h g hg => Policing.robot_route_closed hr.le h hg⟩
  by_contra hc
  obtain ⟨g, hg1, hg2⟩ := Policing.robot_route_evades hr (not_le.1 hc)
  exact hg2 (h g hg1)

def M70_2 (PG PI : ℝ) : Prop :=
  ∀ π, 0 < π → π < 1 → ∃ α β, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ Evidence.reportPost PG PI α β = π

theorem M70_2_iff {PG PI : ℝ} (hG : 0 < PG) (hI : 0 < PI) : M70_2 PG PI ↔ True :=
  iff_true_intro fun _ h0 h1 => Evidence.uncalibrated_any_posterior hG hI h0 h1

end Market
end Clauses
end Lex
