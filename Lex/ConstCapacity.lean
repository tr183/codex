import Lex.Basic

namespace Lex
namespace ConstCapacity

open Finset

variable {Ω A S T : Type*} [Fintype Ω] [Fintype T] [DecidableEq T]

def EV (p : Ω → ℝ) (u : A → Ω → ℝ) (act : Ω → A) : ℝ := ∑ ω, p ω * u (act ω) ω

def Understands (σ : Ω → S) (τ : Ω → T) : Prop := ∃ g : T → S, ∀ ω, σ ω = g (τ ω)

def Weighs (p : Ω → ℝ) (u : A → Ω → ℝ) (τ : Ω → T) (d : T → A) : Prop :=
  ∀ t a, ∑ ω ∈ univ.filter (fun ω => τ ω = t), p ω * u a ω ≤ ∑ ω ∈ univ.filter (fun ω => τ ω = t), p ω * u (d t) ω

theorem fiber_le {p : Ω → ℝ} {u : A → Ω → ℝ} {τ : Ω → T} {d : T → A} (hW : Weighs p u τ d) {act : Ω → A}
    (hact : ∀ t, ∃ a, ∀ ω, τ ω = t → act ω = a) : EV p u act ≤ EV p u (fun ω => d (τ ω)) := by
  unfold EV
  rw [← Finset.sum_fiberwise univ τ (fun ω => p ω * u (act ω) ω),
    ← Finset.sum_fiberwise univ τ (fun ω => p ω * u (d (τ ω)) ω)]
  refine Finset.sum_le_sum fun t _ => ?_
  obtain ⟨a, ha⟩ := hact t
  have e1 : ∑ ω ∈ univ.filter (fun ω => τ ω = t), p ω * u (act ω) ω =
      ∑ ω ∈ univ.filter (fun ω => τ ω = t), p ω * u a ω :=
    Finset.sum_congr rfl fun ω hω => by rw [ha ω (Finset.mem_filter.1 hω).2]
  have e2 : ∑ ω ∈ univ.filter (fun ω => τ ω = t), p ω * u (d (τ ω)) ω =
      ∑ ω ∈ univ.filter (fun ω => τ ω = t), p ω * u (d t) ω :=
    Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2]
  rw [e1, e2]
  exact hW t a

theorem own_choice_ge {p : Ω → ℝ} {u : A → Ω → ℝ} {σ : Ω → S} {τ : Ω → T} {d : T → A}
    (hU : Understands σ τ) (hW : Weighs p u τ d) (f : S → A) :
    EV p u (fun ω => f (σ ω)) ≤ EV p u (fun ω => d (τ ω)) := by
  obtain ⟨g, hg⟩ := hU
  exact fiber_le hW fun t => ⟨f (g t), fun ω hω => by rw [hg ω, hω]⟩

theorem override_le {p : Ω → ℝ} {u : A → Ω → ℝ} {σ : Ω → S} {τ : Ω → T} {d : T → A}
    (hU : Understands σ τ) (hW : Weighs p u τ d) (f : S → A) (O : Set T) [DecidablePred (· ∈ O)] :
    EV p u (fun ω => if τ ω ∈ O then f (σ ω) else d (τ ω)) ≤ EV p u (fun ω => d (τ ω)) := by
  obtain ⟨g, hg⟩ := hU
  refine fiber_le hW fun t => ⟨if t ∈ O then f (g t) else d t, fun ω hω => ?_⟩
  rw [hg ω, hω]

def uB (a ω : Bool) : ℝ := if a = ω then 1 else 0

noncomputable def pB (_ : Bool) : ℝ := 1 / 2

theorem EV_official : EV pB uB (fun ω => id ω) = 1 := by
  simp [EV, uB, pB]

theorem understand_needed (d : Unit → Bool) :
    Weighs pB uB (fun _ => ()) (fun _ => true) ∧
    EV pB uB (fun ω => d ((fun _ : Bool => ()) ω)) < EV pB uB (fun ω => id ω) := by
  refine ⟨fun t a => ?_, ?_⟩
  · cases a <;> simp [uB, pB, Finset.filter_true_of_mem]
  · rw [EV_official]
    cases h : d () <;> simp [EV, uB, pB, h] <;> norm_num

theorem weigh_needed :
    Understands (fun ω : Bool => ω) (fun ω : Bool => ω) ∧ ¬ Weighs pB uB (fun ω : Bool => ω) (fun t => !t) ∧
    EV pB uB (fun ω => (fun t => !t) ((fun ω : Bool => ω) ω)) < EV pB uB (fun ω => id ω) := by
  refine ⟨⟨id, fun _ => rfl⟩, fun h => ?_, ?_⟩
  · have := h true true
    simp [uB, pB] at this
    norm_num at this
  · rw [EV_official]; simp [EV, uB, pB]

theorem communicate_needed (b : Bool) :
    Understands (fun ω : Bool => ω) (fun ω : Bool => ω) ∧ Weighs pB uB (fun ω : Bool => ω) id ∧
    EV pB uB (fun _ => b) < EV pB uB (fun ω => id ω) := by
  refine ⟨⟨id, fun _ => rfl⟩, fun t a => ?_, ?_⟩
  · cases t <;> cases a <;> simp [uB, pB, Finset.filter_eq']
  · rw [EV_official]; cases b <;> simp [EV, uB, pB] <;> norm_num

end ConstCapacity
end Lex
