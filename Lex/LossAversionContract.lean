import Lex.LossAversion

open Finset

namespace Lex.LossAversion

variable {W : World}

open Classical in

noncomputable def extra (C : Contract W) (r : C.State → W.Being → ℝ) (κ : ℝ) (l : C.Law) (s : C.State)
    (b : W.Being) : ℝ :=
  if W.sentient b then (κ - 1) * max 0 (r s b - C.welfare l s b) else 0

theorem extra_nonneg (C : Contract W) (r : C.State → W.Being → ℝ) {κ : ℝ} (hκ : 1 ≤ κ) (l : C.Law) (s : C.State)
    (b : W.Being) : 0 ≤ extra C r κ l s b := by
  unfold extra
  split_ifs
  · exact mul_nonneg (by linarith) (le_max_left _ _)
  · exact le_refl _

theorem extra_eq_zero_of_le (C : Contract W) (r : C.State → W.Being → ℝ) (κ : ℝ) {l : C.Law} {s : C.State}
    {b : W.Being} (h : r s b ≤ C.welfare l s b) : extra C r κ l s b = 0 := by
  unfold extra
  split_ifs
  · rw [max_eq_left (by linarith), mul_zero]
  · rfl

noncomputable def refDep (C : Contract W) (r : C.State → W.Being → ℝ) (κ : ℝ) (hκ : 1 ≤ κ) : Contract W :=
  { C with
    welfare := fun l s b => C.welfare l s b - extra C r κ l s b
    suffering := fun l s b => C.suffering l s b + extra C r κ l s b
    payoffIf := fun l s b a => C.payoffIf l s b a - extra C r κ l s b
    suffering_nonneg := fun l s b => add_nonneg (C.suffering_nonneg l s b) (extra_nonneg C r hκ l s b)
    suffering_sentient := fun l s b hb => by
      simp only [extra, if_neg hb, add_zero]
      exact C.suffering_sentient l s b hb
    welfare_eq := fun l s b => by
      show C.welfare l s b - extra C r κ l s b = _ - (C.suffering l s b + extra C r κ l s b)
      rw [C.welfare_eq]; ring
    payoff_act := fun l s b => by
      show C.payoffIf l s b (C.act l s b) - extra C r κ l s b = C.welfare l s b - extra C r κ l s b + C.malice l s b
      rw [C.payoff_act]; ring
    self_interest := fun l s b ha hs a => by
      show C.payoffIf l s b a - extra C r κ l s b ≤ C.payoffIf l s b (C.act l s b) - extra C r κ l s b
      linarith [C.self_interest l s b ha hs a] }

variable (C : Contract W) (r : C.State → W.Being → ℝ) {κ : ℝ} (hκ : 1 ≤ κ)

theorem welfare_refDep_def (l : C.Law) (s : C.State) (b : W.Being) :
    (refDep C r κ hκ).welfare l s b = C.welfare l s b - extra C r κ l s b := rfl

theorem welfare_refDep {l : C.Law} {s : C.State} {b : W.Being} (hb : W.sentient b) :
    (refDep C r κ hκ).welfare l s b = r s b + v κ (C.welfare l s b - r s b) := by
  rw [welfare_refDep_def]
  unfold extra
  rw [if_pos hb]
  rcases le_total (r s b) (C.welfare l s b) with h | h
  · rw [max_eq_left (by linarith), v_of_nonneg hκ (by linarith)]; ring
  · rw [max_eq_right (by linarith), v_of_nonpos hκ (by linarith)]; ring

theorem welfare_le (l : C.Law) (s : C.State) (b : W.Being) :
    (refDep C r κ hκ).welfare l s b ≤ C.welfare l s b := by
  rw [welfare_refDep_def]; linarith [extra_nonneg C r hκ l s b]

theorem welfare_eq_of_le {l : C.Law} {s : C.State} {b : W.Being} (h : r s b ≤ C.welfare l s b) :
    (refDep C r κ hκ).welfare l s b = C.welfare l s b := by
  rw [welfare_refDep_def, extra_eq_zero_of_le C r κ h, sub_zero]

theorem refDep_one (l : C.Law) (s : C.State) (b : W.Being) :
    (refDep C r 1 (le_refl 1)).welfare l s b = C.welfare l s b := by
  rw [welfare_refDep_def]; simp [extra]

theorem value_refDep_le {φ : ℝ → ℝ} (hφ : Monotone φ) (T : ℕ) (l : C.Law) :
    (refDep C r κ hκ).value T φ l ≤ C.value T φ l :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hφ (welfare_le C r hκ l s b)) (C.weight_pos s b).le

theorem value_refDep_ref (l₀ : C.Law) (T : ℕ) (φ : ℝ → ℝ) :
    (refDep C (C.welfare l₀) κ hκ).value T φ l₀ = C.value T φ l₀ := by
  show ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare l₀ s b - extra C (C.welfare l₀) κ l₀ s b)
    = ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare l₀ s b)
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  rw [extra_eq_zero_of_le C _ κ (le_refl _), sub_zero]

variable {C}

theorem superior_of_superior_ref {l₀ l : C.Law} (h : (refDep C (C.welfare l₀) κ hκ).Superior l l₀) :
    C.Superior l l₀ := by
  obtain ⟨hp, φ, hφ, hs⟩ := h
  refine ⟨hp.mono fun T hT ψ hψ => ?_, φ, hφ, hs.mono fun T hT => ?_⟩
  · have := hT ψ hψ
    rw [value_refDep_ref] at this
    exact this.trans (value_refDep_le C _ hκ hψ.1 T l)
  · rw [value_refDep_ref] at hT
    exact hT.trans_le (value_refDep_le C _ hκ hφ.1 T l)

theorem superior_ref {l₀ l : C.Law} (h : C.Superior l₀ l) : (refDep C (C.welfare l₀) κ hκ).Superior l₀ l := by
  obtain ⟨hp, φ, hφ, hs⟩ := h
  refine ⟨hp.mono fun T hT ψ hψ => ?_, φ, hφ, hs.mono fun T hT => ?_⟩
  · rw [value_refDep_ref]
    exact (value_refDep_le C _ hκ hψ.1 T l).trans (hT ψ hψ)
  · rw [value_refDep_ref]
    exact (value_refDep_le C _ hκ hφ.1 T l).trans_lt hT

theorem paretoBetter_ref {l₀ l : C.Law} (h : C.ParetoBetter l₀ l) :
    (refDep C (C.welfare l₀) κ hκ).ParetoBetter l₀ l := by
  refine ⟨fun s b => ?_, ?_⟩
  · exact (welfare_le C _ hκ l s b).trans ((h.1 s b).trans (welfare_eq_of_le C _ hκ (le_refl _)).ge)
  · obtain ⟨s, b, hb⟩ := h.2
    refine ⟨s, b, ?_⟩
    exact (welfare_le C _ hκ l s b).trans_lt (hb.trans_le (welfare_eq_of_le C _ hκ (le_refl _)).ge)

theorem not_justified_ref {l₀ l : C.Law} (h0 : l₀ ∈ C.feasible) (h : C.Superior l₀ l) :
    ¬ (refDep C (C.welfare l₀) κ hκ).Justified l :=
  fun hj => hj.2 l₀ h0 (superior_ref hκ h)

theorem justified_ref {l₀ : C.Law} (h : C.Justified l₀) : (refDep C (C.welfare l₀) κ hκ).Justified l₀ :=
  ⟨h.1, fun l hl hs => h.2 l hl (superior_of_superior_ref hκ hs)⟩

end Lex.LossAversion
