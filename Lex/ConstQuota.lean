import Lex.Basic

namespace Lex
namespace ConstQuota

def HZ (r : ℝ) : Prop := 0 < r ∧ r ≤ 1

def s (r p : ℝ) : ℝ := r + p - r * p

noncomputable def Q (α β r p : ℝ) : ℝ := α * s r p / (α * s r p + β * r)

theorem s_ge {r p : ℝ} (hr : HZ r) (hp0 : 0 ≤ p) : r ≤ s r p := by
  unfold s; nlinarith [hr.2]

theorem s_pos {r p : ℝ} (hr : HZ r) (hp0 : 0 ≤ p) : 0 < s r p := lt_of_lt_of_le hr.1 (s_ge hr hp0)

theorem passage_cost {α r a : ℝ} (hr : HZ r) : a = α + (1 - r) * a ↔ a = α / r := by
  have hr0 := hr.1.ne'
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

theorem rejection_cost {β r p b : ℝ} (hr : HZ r) (hp0 : 0 ≤ p) :
    b = β + (1 - r) * (1 - p) * b ↔ b = β / s r p := by
  have hs := (s_pos hr hp0).ne'
  have e : s r p = 1 - (1 - r) * (1 - p) := by unfold s; ring
  constructor
  · intro h; rw [eq_div_iff hs, e]; linarith
  · intro h; rw [h]; field_simp; rw [e]; ring

theorem quota_eq {α β r p : ℝ} (hr : HZ r) (hp0 : 0 ≤ p) (hα : 0 < α) (hβ : 0 < β) :
    (α / r) / (α / r + β / s r p) = Q α β r p := by
  have hr0 := hr.1.ne'
  have hs := s_pos hr hp0
  unfold Q
  have h1 : 0 < α * s r p + β * r := by nlinarith [hr.1]
  field_simp

theorem quota_zero {α β r : ℝ} (hr : HZ r) (hαβ : 0 < α + β) : Q α β r 0 = α / (α + β) := by
  unfold Q s
  have hr0 := hr.1.ne'
  have : α * (r + 0 - r * 0) + β * r = (α + β) * r := by ring
  rw [this, show α * (r + 0 - r * 0) = α * r by ring, mul_div_mul_right _ _ hr0]

theorem quota_mono {α β r p p' : ℝ} (hr : HZ r) (hα : 0 < α) (hβ : 0 < β) (hp0 : 0 ≤ p) (hpp : p ≤ p') :
    Q α β r p ≤ Q α β r p' := by
  unfold Q
  have hs := s_pos hr hp0
  have hs' := s_pos hr (hp0.trans hpp)
  have hss : s r p ≤ s r p' := by unfold s; nlinarith [hr.2]
  have d1 : 0 < α * s r p + β * r := by nlinarith [hr.1]
  have d2 : 0 < α * s r p' + β * r := by nlinarith [hr.1]
  rw [div_le_div_iff₀ d1 d2]
  have := mul_le_mul_of_nonneg_left hss (le_of_lt (mul_pos (mul_pos hα hβ) hr.1))
  nlinarith

theorem quota_nonneg {α β r p : ℝ} (hr : HZ r) (hα : 0 < α) (hβ : 0 < β) (hp0 : 0 ≤ p) : 0 ≤ Q α β r p := by
  unfold Q
  have hs := s_pos hr hp0
  exact div_nonneg (by positivity) (by nlinarith [hr.1])

theorem quota_lt_one {α β r p : ℝ} (hr : HZ r) (hα : 0 < α) (hβ : 0 < β) (hp0 : 0 ≤ p) : Q α β r p < 1 := by
  unfold Q
  have hs := s_pos hr hp0
  rw [div_lt_one (by nlinarith [hr.1])]
  nlinarith [mul_pos hβ hr.1]

theorem no_hazard_unanimity {α β p : ℝ} (hα : 0 < α) (hp : 0 < p) : Q α β 0 p = 1 := by
  unfold Q s
  have : α * (0 + p - 0 * p) ≠ 0 := by simp; exact ⟨hα.ne', hp.ne'⟩
  rw [mul_zero, add_zero, div_self this]

theorem unanimity_not_fixed {α β r p ε w Wc : ℝ} (hr : HZ r) (hα : 0 < α) (hβ : 0 < β) (hp0 : 0 ≤ p)
    (hpε : p ≤ ε * r) (hW : 0 < Wc) (hw : 0 ≤ w) (hsmall : w * (α * (1 + ε)) < (Wc - w) * β) :
    Q α β r p < 1 - w / Wc := by
  unfold Q
  have hs := s_pos hr hp0
  have hsle : s r p ≤ r * (1 + ε) := by unfold s; nlinarith [hr.1, hr.2]
  have d1 : 0 < α * s r p + β * r := by nlinarith [hr.1]
  rw [div_lt_iff₀ d1, sub_mul, div_mul_eq_mul_div, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hW]
  have h1 : w * (α * s r p) ≤ w * (α * (r * (1 + ε))) := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsle hα.le) hw
  have h2 : w * (α * (1 + ε)) * r < (Wc - w) * β * r := mul_lt_mul_of_pos_right hsmall hr.1
  nlinarith

theorem fixed_point_exists {α β r : ℝ} (hr : HZ r) (hα : 0 < α) (hβ : 0 < β) {p : ℝ → ℝ}
    (hpc : ContinuousOn p (Set.Icc 0 1)) (hp : ∀ q ∈ Set.Icc (0 : ℝ) 1, p q ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q ∈ Set.Icc (0 : ℝ) 1, Q α β r (p q) = q := by
  have hcQ : ContinuousOn (fun q => Q α β r (p q)) (Set.Icc 0 1) := by
    have e : (fun q => Q α β r (p q)) =
        fun q => α * (r + p q - r * p q) / (α * (r + p q - r * p q) + β * r) := rfl
    rw [e]
    refine ContinuousOn.div ?_ ?_ ?_
    · exact continuousOn_const.mul ((continuousOn_const.add hpc).sub (continuousOn_const.mul hpc))
    · exact (continuousOn_const.mul ((continuousOn_const.add hpc).sub (continuousOn_const.mul hpc))).add
        continuousOn_const
    · intro x hx
      have h1 := s_pos hr (hp x hx).1
      unfold s at h1
      have h2 : 0 < α * (r + p x - r * p x) + β * r := by nlinarith [mul_pos hα h1, mul_pos hβ hr.1]
      exact h2.ne'
  have hcont : ContinuousOn (fun q => q - Q α β r (p q)) (Set.Icc 0 1) := continuousOn_id.sub hcQ
  have h0 : (fun q => q - Q α β r (p q)) 0 ≤ 0 := by
    show 0 - Q α β r (p 0) ≤ 0
    linarith [quota_nonneg hr hα hβ (hp 0 ⟨le_rfl, zero_le_one⟩).1]
  have h1 : 0 ≤ (fun q => q - Q α β r (p q)) 1 := by
    show 0 ≤ 1 - Q α β r (p 1)
    linarith [quota_lt_one hr hα hβ (hp 1 ⟨zero_le_one, le_rfl⟩).1]
  obtain ⟨q, hq, hfq⟩ := intermediate_value_Icc zero_le_one hcont ⟨h0, h1⟩
  exact ⟨q, hq, by simp only at hfq; linarith⟩

theorem fixed_point_interior {α β r ε w Wc : ℝ} (hr : HZ r) (hα : 0 < α) (hβ : 0 < β) {p : ℝ → ℝ}
    (hp : ∀ q ∈ Set.Icc (0 : ℝ) 1, p q ∈ Set.Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hfix : Q α β r (p q) = q) :
    α / (α + β) ≤ q ∧ ((∀ x ∈ Set.Icc (0 : ℝ) 1, p x ≤ ε * r) → 0 < Wc → 0 ≤ w →
      w * (α * (1 + ε)) < (Wc - w) * β → q < 1 - w / Wc) := by
  refine ⟨?_, fun hε hW hw hs => ?_⟩
  · rw [← hfix, ← quota_zero hr (by linarith)]
    exact quota_mono hr hα hβ le_rfl (hp q hq).1
  · rw [← hfix]
    exact unanimity_not_fixed hr hα hβ (hp q hq).1 (hε q hq) hW hw hs

theorem hz_band {r : ℝ} (h0 : 1 / 10 ≤ r) (h1 : r ≤ 8 / 10) : HZ r := ⟨by linarith, by linarith⟩

theorem unanimity_not_fixed_band {α β r p ε w Wc : ℝ} (h0 : 1 / 10 ≤ r) (h1 : r ≤ 8 / 10) (hα : 0 < α) (hβ : 0 < β)
    (hp0 : 0 ≤ p) (hε : 0 ≤ ε) (hpε : p ≤ ε / 10) (hW : 0 < Wc) (hw : 0 ≤ w)
    (hsmall : w * (α * (1 + ε)) < (Wc - w) * β) : Q α β r p < 1 - w / Wc :=
  unanimity_not_fixed (hz_band h0 h1) hα hβ hp0 (by nlinarith) hW hw hsmall

end ConstQuota
end Lex
