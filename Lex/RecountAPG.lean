import Lex.Recount
import Lex.CoreOD

open Finset

namespace Lex.Population.Recount

open Contract

variable {W₁ W₂ : World} {C₁ : Contract W₁} {C₂ : Contract W₂}

structure ConductKept (R : Recount C₁ C₂) (cap₁ : W₁.Being → Prop) (cap₂ : W₂.Being → Prop) where
  conduct_iff : ∀ s s', C₂.conduct (R.state s') = C₂.conduct (R.state s) ↔ C₁.conduct s' = C₁.conduct s
  capL : W₁.Lineage → Prop
  cap₁_iff : ∀ b, cap₁ b ↔ capL (W₁.lineage b)
  cap₂_iff : ∀ b, cap₂ b ↔ capL (R.lin.symm (W₂.lineage b))

variable (R : Recount C₁ C₂)

theorem valueP_uniform_eq (T : ℕ) (φ : ℝ → ℝ) {w₁ : C₁.State → W₁.Being → ℝ} {w₂ : C₂.State → W₂.Being → ℝ}
    (u : C₁.State → W₁.Lineage → ℝ) (h₁ : ∀ s b, w₁ s b = u s (W₁.lineage b))
    (h₂ : ∀ s b, w₂ s b = u (R.state.symm s) (R.lin.symm (W₂.lineage b))) :
    valueP C₂ T φ w₂ = valueP C₁ T φ w₁ := by
  classical
  rw [valueP_uniform C₂ R.gen₂ T φ _ (fun s L => u (R.state.symm s) (R.lin.symm L)) h₂,
    valueP_uniform C₁ R.gen₁ T φ _ u h₁]
  have himg : (W₂.upto T).image W₂.lineage = ((W₁.upto T).image W₁.lineage).map R.lin.toEmbedding := by
    ext L₂
    rw [Finset.mem_map_equiv, Finset.mem_image, Finset.mem_image]
    have h := R.horizon T (R.lin.symm L₂)
    rw [Equiv.apply_symm_apply] at h
    simp only [World.mem_upto]
    exact h.symm
  rw [himg]
  symm
  refine Finset.sum_equiv R.state (fun s => by simp [C₁.mem_states, C₂.mem_states]) fun s _ => ?_
  rw [R.prob_eq, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun L _ => ?_
  simp [R.standing_eq]

variable {R} {cap₁ : W₁.Being → Prop} {cap₂ : W₂.Being → Prop}

open Classical in

theorem valueP_read_eq (K : R.ConductKept cap₁ cap₂) (T : ℕ) (φ : ℝ → ℝ) {w₁ : C₁.State → W₁.Being → ℝ}
    {w₂ : C₂.State → W₂.Being → ℝ} (u : C₁.State → W₁.Lineage → ℝ) (h₁ : ∀ s b, w₁ s b = u s (W₁.lineage b))
    (h₂ : ∀ s b, w₂ s b = u (R.state.symm s) (R.lin.symm (W₂.lineage b))) :
    valueP C₂ T φ (C₂.apgProfile cap₂ w₂) = valueP C₁ T φ (C₁.apgProfile cap₁ w₁) := by
  refine valueP_uniform_eq R T φ (fun s L => if K.capL L then
    (∑ t ∈ C₁.states, if C₁.conduct t = C₁.conduct s then C₁.prob t * u t L else 0) /
      ∑ t ∈ C₁.states, if C₁.conduct t = C₁.conduct s then C₁.prob t else 0 else u s L) (fun s b => ?_) fun s b => ?_
  · unfold Contract.apgProfile Contract.conductPart
    simp only [K.cap₁_iff b, Finset.sum_filter, h₁]
  · unfold Contract.apgProfile Contract.conductPart
    have e : ∀ (g : C₁.State → ℝ), (∑ t ∈ C₂.states, if C₂.conduct t = C₂.conduct s then C₂.prob t * g (R.state.symm t) else 0) =
        ∑ t ∈ C₁.states, if C₁.conduct t = C₁.conduct (R.state.symm s) then C₁.prob t * g t else 0 := fun g => by
      symm
      refine Finset.sum_equiv R.state (fun s => by simp [C₁.mem_states, C₂.mem_states]) fun t _ => ?_
      have := K.conduct_iff (R.state.symm s) t
      rw [Equiv.apply_symm_apply] at this
      simp only [this, R.prob_eq, Equiv.symm_apply_apply]
    have e1 := e fun t => u t (R.lin.symm (W₂.lineage b))
    have e2 := e fun _ => 1
    simp only [mul_one] at e2
    simp only [K.cap₂_iff b, Finset.sum_filter, h₂]
    rw [e1, e2]

theorem compare_iff {w₁ v₁ : C₁.State → W₁.Being → ℝ} {w₂ v₂ : C₂.State → W₂.Being → ℝ}
    (hw : ∀ T φ, valueP C₂ T φ w₂ = valueP C₁ T φ w₁) (hv : ∀ T φ, valueP C₂ T φ v₂ = valueP C₁ T φ v₁) :
    (PrefersP C₂ w₂ v₂ ↔ PrefersP C₁ w₁ v₁) ∧ (SuperiorP C₂ w₂ v₂ ↔ SuperiorP C₁ w₁ v₁) := by
  unfold Contract.SuperiorP Contract.PrefersP
  simp only [hw, hv, and_self]

theorem justifiedAPG_iff (K : R.ConductKept cap₁ cap₂) (l : C₁.Law) :
    C₂.JustifiedAPG cap₂ (R.law l) ↔ C₁.JustifiedAPG cap₁ l := by
  have v : ∀ k : C₁.Law, ∀ T φ, valueP C₂ T φ (C₂.apgProfile cap₂ (C₂.welfare (R.law k))) =
      valueP C₁ T φ (C₁.apgProfile cap₁ (C₁.welfare k)) := fun k T φ =>
    valueP_read_eq K T φ (R.u k) (R.uniform₁ k) (R.uniform₂ k)
  refine and_congr (R.feasible_iff l) ⟨fun h k hk hs => ?_, fun h k hk hs => ?_⟩
  · exact h (R.law k) ((R.feasible_iff k).2 hk) ((compare_iff (v k) (v l)).2.2 hs)
  · obtain ⟨k, rfl⟩ := R.law.surjective k
    exact h k ((R.feasible_iff k).1 hk) ((compare_iff (v k) (v l)).2.1 hs)

theorem sufferingTest_apg_iff (U : R.Uniform) (K : R.ConductKept cap₁ cap₂) {S₁ : Set C₁.Law} {S₂ : Set C₂.Law}
    (hS : ∀ k, R.law k ∈ S₂ ↔ k ∈ S₁) (l : C₁.Law) :
    SufferingTest C₂ (C₂.apgProfile cap₂) S₂ (R.law l) ↔ SufferingTest C₁ (C₁.apgProfile cap₁) S₁ l := by
  have v : ∀ k : C₁.Law, ∀ T φ, valueP C₂ T φ (C₂.apgProfile cap₂ (C₂.welfare (R.law k))) =
      valueP C₁ T φ (C₁.apgProfile cap₁ (C₁.welfare k)) := fun k T φ =>
    valueP_read_eq K T φ (R.u k) (R.uniform₁ k) (R.uniform₂ k)
  have n : ∀ k : C₁.Law, ∀ T φ, valueP C₂ T φ (C₂.apgProfile cap₂ (negS C₂ (R.law k))) =
      valueP C₁ T φ (C₁.apgProfile cap₁ (negS C₁ k)) := fun k T φ =>
    valueP_read_eq K T φ (fun s L => -U.v k s L) (fun s b => by simp only [negS, U.suffering₁])
      (fun s b => by simp only [negS, U.suffering₂])
  constructor
  · intro h k hk hs
    exact (compare_iff (v l) (v k)).1.1 (h (R.law k) ((hS k).2 hk) ((compare_iff (n k) (n l)).2.2 hs))
  · intro h k hk hs
    obtain ⟨k, rfl⟩ := R.law.surjective k
    exact (compare_iff (v l) (v k)).1.2 (h k ((hS k).1 hk) ((compare_iff (n k) (n l)).2.1 hs))

theorem sufferingTest_id_iff (U : R.Uniform) {S₁ : Set C₁.Law} {S₂ : Set C₂.Law} (hS : ∀ k, R.law k ∈ S₂ ↔ k ∈ S₁)
    (l : C₁.Law) : SufferingTest C₂ id S₂ (R.law l) ↔ SufferingTest C₁ id S₁ l := by
  have v : ∀ k : C₁.Law, ∀ T φ, valueP C₂ T φ (C₂.welfare (R.law k)) = valueP C₁ T φ (C₁.welfare k) :=
    fun k T φ => R.value_eq T φ k
  have n := fun k : C₁.Law => fun T φ => valueP_negS_eq U T φ k
  constructor
  · intro h k hk hs
    exact (compare_iff (v l) (v k)).1.1 (h (R.law k) ((hS k).2 hk) ((compare_iff (n k) (n l)).2.2 hs))
  · intro h k hk hs
    obtain ⟨k, rfl⟩ := R.law.surjective k
    exact (compare_iff (v l) (v k)).1.2 (h k ((hS k).1 hk) ((compare_iff (n k) (n l)).2.1 hs))

end Lex.Population.Recount

#print axioms Lex.Population.Recount.justifiedAPG_iff
#print axioms Lex.Population.Recount.sufferingTest_apg_iff
