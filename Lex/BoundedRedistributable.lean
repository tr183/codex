import Lex.BoundedTransfers

open Finset

namespace Lex

namespace Contract

variable {W : World} {C : Contract W}

def BoundedRedistributable (C : Contract W) (G : Finset W.Being) (l' : C.Law) : Prop :=
  l' ∈ C.feasible ∧ ∀ τ : C.State → W.Being → ℝ, (∀ s, ∑ b ∈ G, τ s b = 0) →
    (∀ s, ∀ b ∈ G, WithinReach C s b (C.welfare l' s b + τ s b)) → ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' τ

variable {G : Finset W.Being} {l l' : C.Law}

theorem BoundedRedistributable.feasible (hR : BoundedRedistributable C G l') : l' ∈ C.feasible := hR.1

theorem BoundedTransfers.boundedRedistributable (hB : BoundedTransfers C G) (hl' : l' ∈ C.feasible) :
    BoundedRedistributable C G l' :=
  ⟨hl', fun τ hτ hreach => hB l' hl' τ hτ hreach⟩

theorem boundedTransfers_iff : BoundedTransfers C G ↔ ∀ l' ∈ C.feasible, BoundedRedistributable C G l' :=
  ⟨fun hB _ hl' => hB.boundedRedistributable hl', fun h l' hl' τ hτ hreach => (h l' hl').2 τ hτ hreach⟩

theorem Redistributable.bounded (hR : Redistributable C G l') (hl' : l' ∈ C.feasible) :
    BoundedRedistributable C G l' :=
  ⟨hl', fun τ hτ _ => hR τ hτ⟩

theorem BoundedRedistributable.withTransfers (hR : BoundedRedistributable C G l') (τ : C.State → W.Being → ℝ)
    (hτ : ∀ s, ∑ b ∈ G, τ s b = 0) (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (C.welfare l' s b + τ s b)) :
    ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' τ :=
  hR.2 τ hτ hreach

theorem BoundedRedistributable.sharesGain (hR : BoundedRedistributable C G l') (hl : l ∈ C.feasible)
    (hge : ∀ s, total C G l s ≤ total C G l' s) : SharesGain C G l l' := by
  classical
  have hl' := hR.1
  let m : C.State → W.Being → ℝ := fun s b => max (C.welfare l s b) (C.welfare l' s b)
  let H : C.State → ℝ := fun s => ∑ b ∈ G, (m s b - C.welfare l s b)
  let D : C.State → ℝ := fun s => total C G l' s - total C G l s
  let θ : C.State → ℝ := fun s => D s / H s
  have hH0 : ∀ s, 0 ≤ H s := fun s =>
    Finset.sum_nonneg fun b _ => sub_nonneg.2 (le_max_left (C.welfare l s b) (C.welfare l' s b))
  have hD0 : ∀ s, 0 ≤ D s := fun s => sub_nonneg.2 (hge s)
  have hDH : ∀ s, D s ≤ H s := by
    intro s
    have h1 : ∑ b ∈ G, C.welfare l' s b ≤ ∑ b ∈ G, m s b :=
      Finset.sum_le_sum fun b _ => le_max_right (C.welfare l s b) (C.welfare l' s b)
    have h2 : H s = ∑ b ∈ G, m s b - total C G l s := by
      show ∑ b ∈ G, (m s b - C.welfare l s b) = _
      rw [Finset.sum_sub_distrib]; rfl
    have h3 : D s = ∑ b ∈ G, C.welfare l' s b - total C G l s := rfl
    linarith
  have hθ0 : ∀ s, 0 ≤ θ s := fun s => div_nonneg (hD0 s) (hH0 s)
  have hθ1 : ∀ s, θ s ≤ 1 := fun s => div_le_one_of_le₀ (hDH s) (hH0 s)
  have hθH : ∀ s, θ s * H s = D s := by
    intro s
    rcases (hH0 s).eq_or_lt with h0 | hpos
    · have hD : D s = 0 := le_antisymm (h0 ▸ hDH s) (hD0 s)
      rw [← h0, mul_zero, hD]
    · exact div_mul_cancel₀ _ hpos.ne'
  let t : C.State → W.Being → ℝ := fun s b => C.welfare l s b + θ s * (m s b - C.welfare l s b)
  let τ : C.State → W.Being → ℝ := fun s b => t s b - C.welfare l' s b
  have hτ : ∀ s, ∑ b ∈ G, τ s b = 0 := by
    intro s
    have e : ∑ b ∈ G, τ s b = total C G l s + θ s * H s - total C G l' s := by
      show ∑ b ∈ G, (C.welfare l s b + θ s * (m s b - C.welfare l s b) - C.welfare l' s b) = _
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    rw [e, hθH s]
    show total C G l s + (total C G l' s - total C G l s) - total C G l' s = 0
    ring
  have hlo : ∀ s b, C.welfare l s b ≤ t s b := fun s b =>
    le_add_of_nonneg_right (mul_nonneg (hθ0 s) (sub_nonneg.2 (le_max_left _ _)))
  have hhi : ∀ s b, t s b ≤ m s b := by
    intro s b
    have h1 := hθ1 s
    have h2 : 0 ≤ m s b - C.welfare l s b := sub_nonneg.2 (le_max_left _ _)
    have h3 : θ s * (m s b - C.welfare l s b) ≤ 1 * (m s b - C.welfare l s b) :=
      mul_le_mul_of_nonneg_right h1 h2
    show C.welfare l s b + θ s * (m s b - C.welfare l s b) ≤ m s b
    linarith
  have hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (C.welfare l' s b + τ s b) := by
    intro s b _
    have e : C.welfare l' s b + τ s b = t s b := by show _ + (t s b - _) = _; ring
    rw [e]
    rcases le_total (C.welfare l s b) (C.welfare l' s b) with h | h
    · exact withinReach_of_between hl hl' (hlo s b) ((hhi s b).trans (max_eq_right h).le)
    · exact withinReach_of_between hl hl (hlo s b) ((hhi s b).trans (max_eq_left h).le)
  obtain ⟨l'', hl'', hw⟩ := hR.2 τ hτ hreach
  refine ⟨l'', hl'', τ, hτ, hw, fun s b hb => ?_⟩
  rw [hw s b, ite_eq_left hb]
  have e : C.welfare l' s b + τ s b = t s b := by show _ + (t s b - _) = _; ring
  rw [e]
  exact hlo s b

theorem BoundedRedistributable.not_justified_of_redistribution (hR : BoundedRedistributable C G l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) :
    ¬ C.Justified l := fun hj =>
  (hR.sharesGain hj.1 hge).not_justified hout hgt hj

theorem BoundedRedistributable.not_justified_of_surplus [Nonempty C.State] {κ : C.State → ℝ} {x y : ℝ}
    (hR : BoundedRedistributable C G l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s + x) (hl' : ∀ s, total C G l' s = κ s + y) (hxy : x < y) :
    ¬ C.Justified l := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact hR.not_justified_of_redistribution hout (fun s => by rw [hl, hl']; linarith)
    ⟨s₀, by rw [hl, hl']; linarith⟩

end Contract

end Lex
