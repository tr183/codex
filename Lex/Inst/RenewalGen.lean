import Lex.TermsEmergencies

open Finset

set_option linter.unusedSectionVars false

namespace Lex.TermsEmergencies

open Classical

open Contract (delta prefers_of_delta eventually_value_sub not_superior_of_lt not_superior_of_delta)

variable {W : World} {C : Contract W}

namespace Renewal

variable (R : Renewal C)

theorem q'_nonneg : 0 ≤ R.q' :=
  Finset.sum_nonneg fun s _ => by
    split_ifs
    · exact (C.prob_pos s).le
    · exact le_rfl

theorem delta_eq_gen (φ : ℝ → ℝ) : delta C R.S φ R.renewed R.solo = ∑ b ∈ R.S, C.chance b *
    (R.q * (φ (R.xr b) - φ (R.xs b)) - R.q' * (φ (R.ys b) - φ (R.yr b))) := by
  unfold Contract.delta
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  unfold q q' xr xs ys yr
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [R.welfare_renewed s b hb, R.welfare_solo s b hb]
  by_cases h1 : C.bad s R.exec <;> by_cases h2 : C.bad s R.leg <;> simp [h1, h2] <;> ring

theorem delta_id_gen : delta C R.S id R.renewed R.solo =
    (∑ b ∈ R.S, C.chance b * R.scale b) * (1 - R.θ) * (R.q * R.H - R.q' * R.G) := by
  rw [R.delta_eq_gen, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [id, xr, xs, ys, yr]
  ring

theorem prefers_gen (hGH : R.q' * R.G ≤ R.q * R.H) : C.Prefers R.renewed R.solo :=
  prefers_of_delta R.S R.welfare_out fun φ hφ => by
    rw [R.delta_eq_gen]
    refine Finset.sum_nonneg fun b hb => mul_nonneg (C.chance_pos b).le ?_
    have hs := R.scale_pos b hb
    have hθH : R.θ * R.H ≤ R.H := by nlinarith [R.hH, R.hθ1]
    have hk : 0 ≤ R.scale b * (1 - R.θ) := mul_nonneg hs.le (sub_nonneg.2 R.hθ1.le)
    have hmean : R.q * R.xs b + R.q' * R.ys b ≤ R.q * R.xr b + R.q' * R.yr b := by
      unfold xs xr ys yr
      nlinarith [mul_le_mul_of_nonneg_left hGH hk]
    have := two_state hφ R.q_pos.le R.q'_nonneg (x := R.xs b) (x' := R.xr b) (y := R.ys b) (y' := R.yr b)
      (by unfold xs xr; nlinarith [mul_le_mul_of_nonneg_left hθH hs.le])
      (by unfold xr yr; nlinarith [mul_nonneg hs.le (mul_nonneg R.hθ0 R.hH.le), mul_nonneg hs.le (mul_nonneg R.hθ0 R.hG)])
      hmean
    linarith

theorem min_strict_gen :
    ∃ φ, Chooser φ ∧ ∀ᶠ T in Filter.atTop, C.value T φ R.solo < C.value T φ R.renewed := by
  obtain ⟨b₀, hb₀, hmin⟩ := R.S.exists_min_image R.xr R.nonempty
  set c := R.xr b₀
  refine ⟨fun x => min x c, chooser_min c,
    (eventually_value_sub R.S R.welfare_out (fun x => min x c)).mono fun T hT => ?_⟩
  suffices h : 0 < delta C R.S (fun x => min x c) R.renewed R.solo by linarith
  rw [R.delta_eq_gen]
  have key : ∀ b ∈ R.S, min (R.ys b) c = c ∧ min (R.yr b) c = c ∧ min (R.xr b) c = c := by
    intro b hb
    have hs := R.scale_pos b hb
    have h1 : c ≤ R.xr b := hmin b hb
    have h2 : R.xr b ≤ R.yr b := by
      unfold xr yr; nlinarith [mul_nonneg hs.le (mul_nonneg R.hθ0 R.hH.le), mul_nonneg hs.le (mul_nonneg R.hθ0 R.hG)]
    have h3 : R.yr b ≤ R.ys b := by
      unfold yr ys; nlinarith [mul_nonneg hs.le (mul_nonneg (sub_nonneg.2 R.hθ1.le) R.hG)]
    exact ⟨min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right h1⟩
  refine Finset.sum_pos' (fun b hb => mul_nonneg (C.chance_pos b).le ?_) ⟨b₀, hb₀, mul_pos (C.chance_pos b₀) ?_⟩
  · obtain ⟨e1, e2, e3⟩ := key b hb
    rw [e1, e2, e3, sub_self, mul_zero, sub_zero]
    exact mul_nonneg R.q_pos.le (sub_nonneg.2 (min_le_right _ _))
  · obtain ⟨e1, e2, e3⟩ := key b₀ hb₀
    rw [e1, e2, e3, sub_self, mul_zero, sub_zero]
    have hs := R.scale_pos b₀ hb₀
    have hlt : R.xs b₀ < c := by
      show R.xs b₀ < R.xr b₀
      unfold xs xr; nlinarith [mul_pos hs (mul_pos (sub_pos.2 R.hθ1) R.hH)]
    rw [min_eq_left hlt.le]
    exact mul_pos R.q_pos (by linarith)

theorem superior_gen (hGH : R.q' * R.G ≤ R.q * R.H) : C.Superior R.renewed R.solo :=
  ⟨R.prefers_gen hGH, R.min_strict_gen⟩

theorem solo_not_superior_gen : ¬ C.Superior R.solo R.renewed := by
  obtain ⟨φ, hφ, h⟩ := R.min_strict_gen
  exact not_superior_of_lt hφ h

theorem renewed_not_superior_gen (hHG : R.q * R.H < R.q' * R.G) : ¬ C.Superior R.renewed R.solo := by
  refine not_superior_of_delta R.S (fun s b hb => (R.welfare_out s b hb).symm) chooser_id ?_
  rw [Contract.delta_swap, R.delta_id_gen]
  have hχ : 0 < ∑ b ∈ R.S, C.chance b * R.scale b :=
    Finset.sum_pos (fun b hb => mul_pos (C.chance_pos b) (R.scale_pos b hb)) R.nonempty
  have := mul_pos (mul_pos hχ (sub_pos.2 R.hθ1)) (sub_pos.2 hHG)
  nlinarith

theorem superior_iff_gen : C.Superior R.renewed R.solo ↔ R.q' * R.G ≤ R.q * R.H :=
  ⟨fun h => by by_contra h'; exact R.renewed_not_superior_gen (not_le.1 h') h, R.superior_gen⟩

theorem gen_iff_of_ec (hE : C.EqualBadChance) : R.q' * R.G ≤ R.q * R.H ↔ R.G ≤ R.H := by
  rw [R.q_eq hE]
  exact mul_le_mul_iff_of_pos_left R.q_pos

end Renewal

end Lex.TermsEmergencies
