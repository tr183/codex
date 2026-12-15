import Lex.Checks

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Lex.Inst.ChecksIncidence

open Lex.Checks

noncomputable def α2 : Fin 2 → ℝ := fun _ => 1 / 2
noncomputable def x2 : Fin 2 → ℝ := ![6, 1]
noncomputable def g2 : Fin 2 → ℝ := ![1, 0]
noncomputable def d2 : Fin 2 → ℝ := ![0, 1 / 2]

theorem net_benefit_not_unanimous :
    ∑ i, α2 i * d2 i < ∑ i, α2 i * g2 i ∧
      ∑ i, α2 i * (g2 i - d2 i) = 1 / 4 ∧
      ∑ i, α2 i * min (x2 i) 1 = 1 ∧
      ∑ i, α2 i * min (x2 i + g2 i - d2 i) 1 = 3 / 4 ∧
      ¬ (x2 0 + g2 0 ≤ x2 1 + g2 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [α2, x2, g2, d2, Fin.sum_univ_two, min_def] <;> norm_num

variable {W : World} {C : Contract W} {holder : C.Office → W.Being} {l l' : C.Law}

theorem superior_of_gap (R : Remedy C holder l l') (hp : R.Progressive) (hw : R.burden ≤ R.gain) (k : ℝ)
    (hk : ∀ s b, 0 < R.cost s b → k ≤ C.welfare l' s b) {s0 : C.State} {b0 : W.Being}
    (hprev : 0 < R.prevented s0 b0) (hlow : C.welfare l s0 b0 < k) : C.Superior l' l := by
  refine ⟨R.prefers hp hw, fun z => min z k, chooser_min k, ?_⟩
  have hb0 : b0 ∈ R.affected := by
    by_contra hb
    rw [R.prevented_out s0 hb] at hprev
    exact lt_irrefl _ hprev
  have term : ∀ s b, min (C.welfare l s b) k ≤ min (C.welfare l' s b) k := by
    intro s b
    rcases (R.cost_nonneg s b).eq_or_lt with h0 | hpos
    · refine min_le_min ?_ le_rfl
      rw [R.welfare_eq', ← h0]
      linarith [R.prevented_nonneg s b]
    · rw [min_eq_right (hk s b hpos)]
      exact min_le_right _ _
  have strict : min (C.welfare l s0 b0) k < min (C.welfare l' s0 b0) k := by
    rw [min_eq_left hlow.le]
    rcases (R.cost_nonneg s0 b0).eq_or_lt with h0 | hpos
    · rw [R.welfare_eq', ← h0]
      exact lt_min (by linarith) hlow
    · rw [min_eq_right (hk s0 b0 hpos)]
      exact hlow
  filter_upwards [R.eventually_affected] with T hT
  simp only [Contract.value]
  apply Finset.sum_lt_sum
  · intro s _
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (term s b) (C.weight_pos s b).le
  · refine ⟨s0, C.mem_states s0, ?_⟩
    apply Finset.sum_lt_sum
    · intro b _
      exact mul_le_mul_of_nonneg_left (term s0 b) (C.weight_pos s0 b).le
    · exact ⟨b0, hT hb0, mul_lt_mul_of_pos_left strict (C.weight_pos s0 b0)⟩

theorem superior_of_balanced (R : Remedy C holder l l') (hp : R.Progressive) (hbal : R.gain = R.burden) (k : ℝ)
    (hk : ∀ s b, 0 < R.cost s b → k ≤ C.welfare l' s b) {s0 : C.State} {b0 : W.Being}
    (hprev : 0 < R.prevented s0 b0) (hlow : C.welfare l s0 b0 < k) : C.Superior l' l ∧ ¬ R.Worth :=
  ⟨superior_of_gap R hp hbal.ge k hk hprev hlow, fun h => by unfold Remedy.Worth at h; linarith⟩

noncomputable def α4 : Fin 4 → ℝ := ![1 / 8, 3 / 8, 1 / 8, 3 / 8]
noncomputable def x4 : Fin 4 → ℝ := ![1, 5, 10, 10]
noncomputable def g4 : Fin 4 → ℝ := ![4, 0, 0, 0]
noncomputable def d4 : Fin 4 → ℝ := ![0, 0, 1, 1]

theorem balanced_example :
    ∑ i, α4 i * g4 i = ∑ i, α4 i * d4 i ∧
      ∑ i, α4 i * min (x4 i) 5 = 9 / 2 ∧
      ∑ i, α4 i * min (x4 i + g4 i - d4 i) 5 = 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [α4, x4, g4, d4, Fin.sum_univ_four, min_def] <;> norm_num

theorem copy_gain_eq (R : Remedy C holder l l') :
    R.gain = (mass C (C.bad · (holder R.acting)) -
      mass C (fun s => C.bad s (holder R.acting) ∧ C.bad s (holder R.checking))) * R.harmMass := by
  rw [R.gain_eq, R.mass_stops]

theorem copy_check_prevents (R : Remedy C holder l l')
    (hq : mass C (fun s => C.bad s (holder R.acting) ∧ C.bad s (holder R.checking)) <
      mass C (C.bad · (holder R.acting))) (hH : 0 < R.harmMass) : 0 < R.gain := by
  rw [copy_gain_eq]
  exact mul_pos (sub_pos.2 hq) hH

theorem prevents_nothing_iff (R : Remedy C holder l l') (hH : 0 < R.harmMass) :
    R.gain = 0 ↔ ∀ s, C.bad s (holder R.acting) → C.bad s (holder R.checking) := by
  rw [R.gain_eq, mul_eq_zero, or_iff_left hH.ne']
  unfold Checks.mass Remedy.stops
  rw [Finset.sum_filter, Finset.sum_eq_zero_iff_of_nonneg (fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl])]
  constructor
  · intro h s hb
    by_contra hc
    have h1 := h s (C.mem_states s)
    rw [ite_eq_left ⟨hb, hc⟩] at h1
    exact (C.prob_pos s).ne' h1
  · intro h s _
    rw [ite_eq_right]
    rintro ⟨hb, hc⟩
    exact hc (h s hb)

theorem copy_check_weaker {l₁ l₂ : C.Law} (R : Remedy C holder l l₁) (R' : Remedy C holder l l₂)
    (hact : holder R.acting = holder R'.acting) (hH : R.harmMass = R'.harmMass) (hH0 : 0 ≤ R.harmMass)
    (hq : mass C (fun s => C.bad s (holder R'.acting) ∧ C.bad s (holder R'.checking)) ≤
      mass C (fun s => C.bad s (holder R.acting) ∧ C.bad s (holder R.checking))) :
    R.gain ≤ R'.gain := by
  rw [copy_gain_eq, copy_gain_eq, ← hH, hact]
  rw [hact] at hq
  exact mul_le_mul_of_nonneg_right (by linarith) hH0

theorem copy_check_required (R : Remedy C holder l l') (hZ : 0 < total C) (hp : R.Progressive)
    (hw : R.burden / total C <
      (badChance C (holder R.acting) - jointBad C (holder R.acting) (holder R.checking)) * R.harmMass) :
    C.Superior l' l :=
  R.superior hp ((R.worth_iff hZ).2 hw)

end Lex.Inst.ChecksIncidence
