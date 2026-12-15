import Lex.ContinuumExistence
import Lex.General.Thresholds

open Finset Filter

namespace Lex.FoundationsGaps

open Classical

variable {W : World} {C : Contract W}

theorem sum_phi_ite (φ : ℝ → ℝ) (x : W.Being) (v H : ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (v - if C.bad s x then H else 0) =
      ∑ s ∈ C.states, C.prob s * (if C.bad s x then φ (v - H) else φ (v - 0)) :=
  Finset.sum_congr rfl fun s _ => by split_ifs <;> rfl

theorem central_eq_local (hE : C.EqualBadChance) {holder ch : W.Being} (hh : W.actor holder) (hch : W.actor ch) (φ : ℝ → ℝ) (v H : ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (v - if C.bad s ch then H else 0) =
      ∑ s ∈ C.states, C.prob s * φ (v - if C.bad s holder then H else 0) := by
  rw [sum_phi_ite, sum_phi_ite, Contract.same_chance hE hch hh]

theorem exit_prefers (hE : C.EqualBadChance) {lcen lloc : C.Law} {holder : W.Being → W.Being} {ch : W.Being} {w h : W.Being → ℝ}
    {x : C.State → W.Being → ℝ} (hact : ∀ b, W.actor (holder b)) (hch : W.actor ch)
    (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0)
    (hwl : ∀ s b, C.welfare lloc s b = w b - if C.bad s (holder b) then x s b else 0)
    (hx : ∀ s b, x s b ≤ h b) : C.Prefers lloc lcen := by
  refine Contract.Prefers.of_forall fun T φ hφ => ?_
  rw [Contract.value_eq, Contract.value_eq]
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  unfold Contract.expect
  simp only [hwc, hwl]
  rw [central_eq_local hE (hact b) hch]
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 ?_) (C.prob_pos s).le
  split_ifs
  · linarith [hx s b]
  · exact le_rfl

theorem exit_superior (hE : C.EqualBadChance) {lcen lloc : C.Law} {holder : W.Being → W.Being} {ch : W.Being} {w h : W.Being → ℝ}
    {x : C.State → W.Being → ℝ} (hact : ∀ b, W.actor (holder b)) (hch : W.actor ch)
    (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0)
    (hwl : ∀ s b, C.welfare lloc s b = w b - if C.bad s (holder b) then x s b else 0)
    (hx : ∀ s b, x s b ≤ h b) (hexit : ∃ s₀ b₀, C.bad s₀ (holder b₀) ∧ x s₀ b₀ < h b₀) :
    C.Superior lloc lcen := by
  refine ⟨exit_prefers hE hact hch hwc hwl hx, id, chooser_id, ?_⟩
  obtain ⟨s₀, b₀, hbad, hlt⟩ := hexit
  refine eventually_atTop.2 ⟨W.gen b₀, fun T hT => ?_⟩
  rw [Contract.value_eq, Contract.value_eq]
  have hle : ∀ b, Contract.expect C id lcen b ≤ Contract.expect C id lloc b := fun b => by
    unfold Contract.expect
    simp only [hwc, hwl]
    rw [central_eq_local hE (hact b) hch]
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    simp only [id]
    split_ifs
    · linarith [hx s b]
    · exact le_rfl
  have hlt₀ : Contract.expect C id lcen b₀ < Contract.expect C id lloc b₀ := by
    unfold Contract.expect
    simp only [hwc, hwl]
    rw [central_eq_local hE (hact b₀) hch]
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
    · simp only [id]
      split_ifs
      · linarith [hx s b₀]
      · exact le_rfl
    · simp only [id, hbad, ↓reduceIte]
      linarith
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle b) (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hlt₀ (C.chance_pos b₀)⟩

theorem pool_eq {ι : Type*} (U : Finset ι) (hU : U.Nonempty) (hu : ι → W.Being) (s : C.State) (v H : ℝ) :
    ∑ u ∈ U, (U.card : ℝ)⁻¹ * (v - if C.bad s (hu u) then H else 0) =
      v - H * ((U.filter fun u => C.bad s (hu u)).card / U.card) := by
  have hc : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, nsmul_eq_mul]
  field_simp
  ring

theorem central_avg (hE : C.EqualBadChance) {ι : Type*} {U : Finset ι} (hU : U.Nonempty) {hu : ι → W.Being} {ch : W.Being}
    (hact : ∀ u, W.actor (hu u)) (hch : W.actor ch) (φ : ℝ → ℝ) (v H : ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (v - if C.bad s ch then H else 0) =
      ∑ s ∈ C.states, C.prob s * ∑ u ∈ U, (U.card : ℝ)⁻¹ * φ (v - if C.bad s (hu u) then H else 0) := by
  have hc : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  set E := ∑ s ∈ C.states, C.prob s * φ (v - if C.bad s ch then H else 0)
  calc E = ∑ u ∈ U, (U.card : ℝ)⁻¹ * E := by
        rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc, one_mul]
    _ = ∑ u ∈ U, (U.card : ℝ)⁻¹ * ∑ s ∈ C.states, C.prob s * φ (v - if C.bad s (hu u) then H else 0) :=
        Finset.sum_congr rfl fun u _ => by rw [show E = _ from central_eq_local hE (hact u) hch φ v H]
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by ring

theorem avg_weights {ι : Type*} {U : Finset ι} (hU : U.Nonempty) : ∑ _u ∈ U, (U.card : ℝ)⁻¹ = 1 := by
  have hc : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]

theorem pool_prefers (hE : C.EqualBadChance) {ι : Type*} {U : Finset ι} (hU : U.Nonempty) {hu : ι → W.Being} {ch : W.Being}
    {lcen lpool : C.Law} {w h : W.Being → ℝ} (hact : ∀ u, W.actor (hu u)) (hch : W.actor ch)
    (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0)
    (hwp : ∀ s b, C.welfare lpool s b = ∑ u ∈ U, (U.card : ℝ)⁻¹ * (w b - if C.bad s (hu u) then h b else 0)) :
    C.Prefers lpool lcen := by
  refine Contract.Prefers.of_forall fun T φ hφ => ?_
  rw [Contract.value_eq, Contract.value_eq]
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  unfold Contract.expect
  simp only [hwc, hwp]
  rw [central_avg hE hU hact hch]
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
  have := hφ.2.le_map_sum (t := U) (w := fun _ => (U.card : ℝ)⁻¹)
    (p := fun u => w b - if C.bad s (hu u) then h b else 0) (fun _ _ => by positivity) (avg_weights hU)
    (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul] using this

theorem pool_superior (hE : C.EqualBadChance) {ι : Type*} {U : Finset ι} (hU : U.Nonempty) {hu : ι → W.Being} {ch : W.Being}
    {lcen lpool : C.Law} {w h : W.Being → ℝ} (hact : ∀ u, W.actor (hu u)) (hch : W.actor ch)
    (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0)
    (hwp : ∀ s b, C.welfare lpool s b = ∑ u ∈ U, (U.card : ℝ)⁻¹ * (w b - if C.bad s (hu u) then h b else 0))
    (hh : ∀ b, 0 < h b) (hmix : ∃ s, ∃ u ∈ U, ∃ u' ∈ U, C.bad s (hu u) ∧ ¬ C.bad s (hu u')) :
    C.Superior lpool lcen := by
  refine ⟨pool_prefers hE hU hact hch hwc hwp, ContinuumExistence.φexp, ContinuumExistence.φexp_chooser, ?_⟩
  obtain ⟨s₀, u, hu₁, u', hu₂, hb, hnb⟩ := hmix
  have hpos : ∀ x ∈ U, (0 : ℝ) < (U.card : ℝ)⁻¹ := fun _ _ => by
    have : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
    positivity
  have hstep : ∀ b s, ∑ u ∈ U, (U.card : ℝ)⁻¹ * ContinuumExistence.φexp (w b - if C.bad s (hu u) then h b else 0) ≤
      ContinuumExistence.φexp (∑ u ∈ U, (U.card : ℝ)⁻¹ * (w b - if C.bad s (hu u) then h b else 0)) := fun b s => by
    have := ContinuumExistence.φexp_chooser.2.le_map_sum (t := U) (w := fun _ => (U.card : ℝ)⁻¹)
      (p := fun u => w b - if C.bad s (hu u) then h b else 0) (fun x hx => (hpos x hx).le) (avg_weights hU)
      (fun _ _ => Set.mem_univ _)
    simpa only [smul_eq_mul] using this
  have hlt : ∀ b, Contract.expect C ContinuumExistence.φexp lcen b <
      Contract.expect C ContinuumExistence.φexp lpool b := fun b => by
    unfold Contract.expect
    simp only [hwc, hwp]
    rw [central_avg hE hU hact hch]
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hstep b s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
    have := (ContinuumExistence.φexp_strictConcave.lt_map_sum_iff_of_pos (t := U) (w := fun _ => (U.card : ℝ)⁻¹)
      (p := fun u => w b - if C.bad s₀ (hu u) then h b else 0) hpos (avg_weights hU)
      (fun _ _ => Set.mem_univ _)).2 ⟨u, hu₁, u', hu₂, by simp only [hb, hnb, ↓reduceIte]; linarith [hh b]⟩
    simpa only [smul_eq_mul] using this
  refine eventually_atTop.2 ⟨W.gen ch, fun T hT => ?_⟩
  rw [Contract.value_eq, Contract.value_eq]
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hlt b).le (C.chance_pos b).le)
    ⟨ch, W.mem_upto.2 hT, mul_lt_mul_of_pos_left (hlt ch) (C.chance_pos ch)⟩

theorem rotation_every_iff {X Y k : ℝ} :
    (∀ φ : ℝ → ℝ, Chooser φ → φ X + φ Y ≤ 2 * φ ((X + Y) / 2 - k)) ↔ k ≤ 0 :=
  (General.Thresholds.le_iff_of_mean (p := 1 / 2) (x := X) (y := Y) (z := (X + Y) / 2 - k) two_pos (by norm_num)
    (by norm_num) fun φ => by ring).trans
    (by constructor <;> intro h <;> linarith)

theorem rotation_dominated {X Y k : ℝ} (hXY : Y ≤ X) (hk : (X - Y) / 2 < k) :
    (∀ φ : ℝ → ℝ, Chooser φ → 2 * φ ((X + Y) / 2 - k) ≤ φ X + φ Y) ∧ 2 * ((X + Y) / 2 - k) < X + Y := by
  refine ⟨fun φ hφ => ?_, by linarith⟩
  have h1 : φ ((X + Y) / 2 - k) ≤ φ Y := hφ.1 (by linarith)
  have h2 : φ Y ≤ φ X := hφ.1 hXY
  linarith

theorem rotation_cautious {X Y k : ℝ} (hk : k ≤ (X - Y) / 2) (hk0 : 0 ≤ k) :
    min X ((X + Y) / 2 - k) + min Y ((X + Y) / 2 - k) ≤ 2 * min ((X + Y) / 2 - k) ((X + Y) / 2 - k) ∧
    (k < (X - Y) / 2 →
      min X ((X + Y) / 2 - k) + min Y ((X + Y) / 2 - k) < 2 * min ((X + Y) / 2 - k) ((X + Y) / 2 - k)) := by
  rw [min_self, min_eq_right (by linarith : (X + Y) / 2 - k ≤ X), min_eq_left (by linarith : Y ≤ (X + Y) / 2 - k)]
  exact ⟨by linarith, fun h => by linarith⟩

theorem rotation_split {X Y k : ℝ} (hk0 : 0 < k) (hk : k < (X - Y) / 2) :
    2 * ((X + Y) / 2 - k) < X + Y ∧
      min X ((X + Y) / 2 - k) + min Y ((X + Y) / 2 - k) < 2 * min ((X + Y) / 2 - k) ((X + Y) / 2 - k) :=
  ⟨by linarith, (rotation_cautious hk.le hk0.le).2 hk⟩

end Lex.FoundationsGaps
