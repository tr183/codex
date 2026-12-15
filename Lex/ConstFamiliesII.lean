import Lex.SettledFamilies

namespace Lex
namespace ConstFamiliesII

open Contract Filter Finset

theorem chord_le {φ : ℝ → ℝ} (hφ : Chooser φ) {w X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) (hY : 0 < Y) :
    φ w - φ (w - X) ≤ X / Y * (φ w - φ (w - Y)) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hY]
  linarith [Chooser.drop_ratio hφ w hX hXY]

theorem twoPoint_prefers {φ : ℝ → ℝ} (hφ : Chooser φ) {w a b X Y : ℝ} (ha : 0 ≤ a) (hX : 0 ≤ X)
    (hXY : X ≤ Y) (hab : a * X ≤ b * Y) :
    b * φ (w - Y) + (1 - b) * φ w ≤ a * φ (w - X) + (1 - a) * φ w := by
  rcases (hX.trans hXY).eq_or_lt with hY0 | hY
  · obtain rfl : Y = 0 := hY0.symm
    obtain rfl : X = 0 := le_antisymm hXY hX
    simp only [sub_zero]
    exact le_of_eq (by ring)
  have hb : 0 ≤ b := le_of_mul_le_mul_right (by nlinarith [mul_nonneg ha hX] : 0 * Y ≤ b * Y) hY
  linarith [(Chooser.drops_iff (w := w) ha hb hX hY.le).2 (Or.inr (Or.inr ⟨hXY, hab⟩)) φ hφ]

theorem twoPoint_cautious {w a b X Y : ℝ} (ha : 0 < a) (hY : 0 ≤ Y) (hXY : Y < X) :
    a * min (w - X) (w - Y) + (1 - a) * min w (w - Y) <
      b * min (w - Y) (w - Y) + (1 - b) * min w (w - Y) := by
  rw [min_eq_left (by linarith : w - X ≤ w - Y), min_self, min_eq_right (by linarith : w - Y ≤ w)]
  nlinarith

theorem common_resource {R x₁ x₂ : ℝ} (hR : 0 < R) (h₁ : x₁ = R) (h₂ : x₂ = R) : ¬ x₁ + x₂ ≤ R := by
  intro h
  linarith

section VOI

variable {Θ : Type*} (S : Finset Θ) (p : Θ → ℝ) (uA uB : Θ → ℝ)

theorem voi_nonneg (hp : ∀ θ ∈ S, 0 ≤ p θ) :
    max (∑ θ ∈ S, p θ * uA θ) (∑ θ ∈ S, p θ * uB θ) ≤ ∑ θ ∈ S, p θ * max (uA θ) (uB θ) :=
  max_le (Finset.sum_le_sum fun θ hθ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hp θ hθ))
    (Finset.sum_le_sum fun θ hθ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hp θ hθ))

theorem contingent_iff (k : ℝ) :
    max (∑ θ ∈ S, p θ * uA θ) (∑ θ ∈ S, p θ * uB θ) ≤ (∑ θ ∈ S, p θ * max (uA θ) (uB θ)) - k ↔
      k ≤ (∑ θ ∈ S, p θ * max (uA θ) (uB θ)) - max (∑ θ ∈ S, p θ * uA θ) (∑ θ ∈ S, p θ * uB θ) := by
  constructor <;> intro h <;> linarith

end VOI

theorem uninformative_posterior {π L : ℝ} (hL : 0 < L) : π * L / (π * L + (1 - π) * L) = π := by
  have : π * L + (1 - π) * L = L := by ring
  rw [this, mul_div_assoc, div_self hL.ne', mul_one]

theorem appealed_rate_eq_iff {α rA rN : ℝ} :
    α * rA + (1 - α) * rN = rA ↔ α = 1 ∨ rA = rN := by
  constructor
  · intro h
    have : (1 - α) * (rN - rA) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> ring

theorem dated_prefers {φ : ℝ → ℝ} (hφ : Chooser φ) {p w g d c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 ≤ c) (hz : p * g = (1 - p) * d) :
    p * φ (w + g - c) + (1 - p) * φ (w - d) ≤ φ w := by
  have hj := Chooser.jensen2 hφ hp0 hp1 (a := w + g - c) (b := w - d)
  have hm : p * (w + g - c) + (1 - p) * (w - d) = w - p * c := by linarith
  rw [hm] at hj
  exact hj.trans (hφ.1 (by nlinarith))

theorem dated_util_strict {p w g d c : ℝ} (hp0 : 0 < p) (hc : 0 < c) (hz : p * g = (1 - p) * d) :
    p * (w + g - c) + (1 - p) * (w - d) < w := by
  nlinarith

theorem dated_cautious_strict {p w g d c : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hd : 0 < d) :
    p * min (w + g - c) w + (1 - p) * min (w - d) w < w := by
  rw [min_eq_left (by linarith : w - d ≤ w)]
  have := min_le_right (w + g - c) w
  nlinarith

noncomputable def vTake (φ : ℝ → ℝ) (w S : ℝ) : ℝ := φ w + φ (w + S)

noncomputable def vCons (φ : ℝ → ℝ) (w S x h : ℝ) : ℝ := (1 - h) * (φ (w + x) + φ (w + S - x)) + h * (φ w + φ w)

noncomputable def vHyb (φ : ℝ → ℝ) (w S x h : ℝ) : ℝ := (1 - h) * (φ (w + x) + φ (w + S - x)) + h * (φ w + φ (w + S))

theorem bargain_ge_take {φ : ℝ → ℝ} (hφ : Chooser φ) {w S x : ℝ} (hx : 0 ≤ x) (hxS : 2 * x ≤ S) :
    φ w + φ (w + S) ≤ φ (w + x) + φ (w + S - x) :=
  Chooser.two_point_spread hφ (by linarith) (by linarith) (by linarith)

theorem cons_ge_take_free {φ : ℝ → ℝ} (hφ : Chooser φ) {w S x : ℝ} (hx : 0 ≤ x) (hxS : 2 * x ≤ S) :
    vTake φ w S ≤ vCons φ w S x 0 := by
  unfold vTake vCons
  have := bargain_ge_take hφ (w := w) hx hxS
  linarith

theorem take_ge_cons_of_half {φ : ℝ → ℝ} (hφ : Chooser φ) {w S x h : ℝ} (hx : 0 ≤ x) (hxS : x ≤ S)
    (hh : 1 / 2 ≤ h) (hh1 : h ≤ 1) : vCons φ w S x h ≤ vTake φ w S := by
  unfold vTake vCons
  have h1 : φ (w + x) ≤ φ (w + S) := hφ.1 (by linarith)
  have h2 : φ (w + S - x) ≤ φ (w + S) := hφ.1 (by linarith)
  have h3 : φ w ≤ φ (w + S) := hφ.1 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 - h),
    mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 1 - h),
    mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ 2 * h - 1)]

theorem cons_util_sub (w S x h : ℝ) : vCons id w S x h - vTake id w S = -(h * S) := by
  simp only [vCons, vTake, id]
  ring

theorem cons_cautious_gt {w S x h : ℝ} (hx : 0 < x) (hxS : 2 * x ≤ S) (hh : h < 1 / 2) :
    vTake (fun z => min z (w + x)) w S < vCons (fun z => min z (w + x)) w S x h := by
  simp only [vTake, vCons]
  rw [min_eq_left (by linarith : w ≤ w + x), min_eq_right (by linarith : w + x ≤ w + S),
    min_self, min_eq_right (by linarith : w + x ≤ w + S - x)]
  nlinarith

theorem hyb_ge_take {φ : ℝ → ℝ} (hφ : Chooser φ) {w S x h : ℝ} (hx : 0 ≤ x) (hxS : 2 * x ≤ S) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) : vTake φ w S ≤ vHyb φ w S x h := by
  unfold vTake vHyb
  have := bargain_ge_take hφ (w := w) hx hxS
  nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ 1 - h)]

theorem hyb_ge_cons {φ : ℝ → ℝ} (hφ : Chooser φ) {w S x h : ℝ} (hS : 0 ≤ S) (hh0 : 0 ≤ h) :
    vCons φ w S x h ≤ vHyb φ w S x h := by
  unfold vCons vHyb
  have : φ w ≤ φ (w + S) := hφ.1 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left this hh0]

theorem hyb_util_sub (w S x h : ℝ) : vHyb id w S x h - vCons id w S x h = h * S := by
  simp only [vHyb, vCons, id]
  ring

theorem hyb_cautious_gt {w S x h : ℝ} (hx : 0 < x) (hxS : 2 * x ≤ S) (hh : h < 1) :
    vTake (fun z => min z (w + x)) w S < vHyb (fun z => min z (w + x)) w S x h := by
  simp only [vTake, vHyb]
  rw [min_eq_left (by linarith : w ≤ w + x), min_eq_right (by linarith : w + x ≤ w + S),
    min_self, min_eq_right (by linarith : w + x ≤ w + S - x)]
  nlinarith

theorem hyb_under_cautious {w S x h a : ℝ} (hx : 0 ≤ x) (hxS : x ≤ S) (hh : 0 < h) (ha : a < 0)
    (haS : a ≤ S) :
    (1 - h) * (min (w + x) w + min (w + S - x) w) + h * (min (w + a) w + min (w + S - a) w) <
      vCons (fun z => min z w) w S x h := by
  simp only [vCons]
  rw [min_eq_right (by linarith : w ≤ w + x), min_eq_right (by linarith : w ≤ w + S - x),
    min_eq_left (by linarith : w + a ≤ w), min_eq_right (by linarith : w ≤ w + S - a), min_self]
  nlinarith

section Selves

variable {Ω : Type*} (S : Finset Ω) (p : Ω → ℝ)

theorem present_choice_prefers {φ : ℝ → ℝ} (hφ : Chooser φ) (hp : ∀ ω ∈ S, 0 ≤ p ω) (u v dir : Ω → ℝ)
    (hdir : ∀ ω ∈ S, dir ω = u ω ∨ dir ω = v ω) :
    ∑ ω ∈ S, p ω * φ (dir ω) ≤ ∑ ω ∈ S, p ω * φ (max (u ω) (v ω)) := by
  refine Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hφ.1 ?_) (hp ω hω)
  rcases hdir ω hω with h | h <;> rw [h]
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem honour_prefers_of_mean {φ : ℝ → ℝ} (hφ : Chooser φ) (hp : ∀ ω ∈ S, 0 ≤ p ω) (hp1 : ∑ ω ∈ S, p ω = 1)
    (u : Ω → ℝ) {d : ℝ} (hmean : ∑ ω ∈ S, p ω * u ω ≤ d) :
    ∑ ω ∈ S, p ω * φ (u ω) ≤ φ d := by
  have hj := hφ.2.le_map_sum (t := S) (w := p) (p := u) hp hp1 (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  exact hj.trans (hφ.1 hmean)

theorem keep_cautious_lt (hp : ∀ ω ∈ S, 0 ≤ p ω) (hp1 : ∑ ω ∈ S, p ω = 1) (u : Ω → ℝ) {d : ℝ} {ω₀ : Ω}
    (h₀ : ω₀ ∈ S) (hpos : 0 < p ω₀) (hlow : u ω₀ < d) :
    ∑ ω ∈ S, p ω * min (u ω) d < d := by
  have := Chooser.cautious_lt hp h₀ hpos hlow
  rwa [hp1, one_mul] at this

end Selves

section Records

variable {W : World} {C : Contract W}

theorem prefers_of_records {ι ρ : Type*} (R : Finset ι) (pr : C.Law → ι → ρ)
    (V : ι → ℕ → (ℝ → ℝ) → ρ → ℝ) (hdec : ∀ T φ l, C.value T φ l = ∑ i ∈ R, V i T φ (pr l i))
    {l l' : C.Law} (hrec : ∀ i ∈ R, ∀ᶠ T in atTop, ∀ φ, Chooser φ → V i T φ (pr l' i) ≤ V i T φ (pr l i)) :
    C.Prefers l l' := by
  have h := (Filter.eventually_all_finset R).2 hrec
  refine h.mono fun T hT φ hφ => ?_
  rw [hdec, hdec]
  exact Finset.sum_le_sum fun i hi => hT i hi φ hφ

theorem not_superior_of_prefers {l l' : C.Law} (h : C.Prefers l l') : ¬ C.Superior l' l := by
  rintro ⟨_, φ, hφ, hlt⟩
  obtain ⟨T, h1, h2⟩ := ((h.apply φ hφ).and hlt).exists
  exact absurd h1 (not_le.2 h2)

theorem justified_of_records {ι ρ : Type*} (R : Finset ι) (pr : C.Law → ι → ρ)
    (V : ι → ℕ → (ℝ → ℝ) → ρ → ℝ) (hdec : ∀ T φ l, C.value T φ l = ∑ i ∈ R, V i T φ (pr l i))
    {l : C.Law} (hl : l ∈ C.feasible)
    (hrec : ∀ l' ∈ C.feasible, ∀ i ∈ R, ∀ᶠ T in atTop, ∀ φ, Chooser φ → V i T φ (pr l' i) ≤ V i T φ (pr l i)) :
    C.Justified l :=
  ⟨hl, fun l' hl' => not_superior_of_prefers (prefers_of_records R pr V hdec (hrec l' hl'))⟩

end Records

theorem designation_prefers {φ : ℝ → ℝ} (hφ : Chooser φ) {p cg cv wg wv h A : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hcv : 0 ≤ cv) (hh : 0 < h) (hA : 0 ≤ A) (hprog : wg + h ≤ wv - A) (hbound : cv * p * A ≤ cg * (1 - p) * h) :
    cv * p * (φ wv - φ (wv - A)) ≤ cg * (1 - p) * (φ (wg + h) - φ wg) := by
  have hβ : 0 ≤ cg * (1 - p) :=
    le_of_mul_le_mul_right (by nlinarith [mul_nonneg (mul_nonneg hcv hp0) hA] : 0 * h ≤ cg * (1 - p) * h) hh
  exact Chooser.gain_loss_weighted hφ (mul_nonneg hcv hp0) hβ (by linarith) (by linarith) hprog (by linarith)

theorem designation_cautious {p cg cv wg wv h A : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hcv : 0 < cv) (hh : 0 ≤ h)
    (hreg : wv - A < wg) (hwv : wg ≤ wv) :
    cg * (1 - p) * (min (wg + h) wg - min wg wg) - cv * p * (min wv wg - min (wv - A) wg) < 0 := by
  rw [min_eq_right (by linarith : wg ≤ wg + h), min_self, min_eq_right hwv, min_eq_left hreg.le]
  have : 0 < cv * p := mul_pos hcv hp0
  nlinarith

noncomputable def dv (φ : ℝ → ℝ) (w D π d : ℝ) : ℝ := π * φ (w - D - d) + (1 - π) * φ (w - d)

theorem dv_anti {φ : ℝ → ℝ} (hφ : Chooser φ) {w D π π' d d' : ℝ} (hD : 0 ≤ D) (hπ : 0 ≤ π) (hππ : π ≤ π')
    (hπ' : π' ≤ 1) (hd : d ≤ d') : dv φ w D π' d' ≤ dv φ w D π d := by
  unfold dv
  have a1 : φ (w - D - d') ≤ φ (w - D - d) := hφ.1 (by linarith)
  have a2 : φ (w - d') ≤ φ (w - d) := hφ.1 (by linarith)
  have a3 : φ (w - D - d) ≤ φ (w - d) := hφ.1 (by linarith)
  have hπ'0 : 0 ≤ π' := hπ.trans hππ
  have hq : 0 ≤ 1 - π' := by linarith
  nlinarith [mul_le_mul_of_nonneg_left a1 hπ'0, mul_le_mul_of_nonneg_left a2 hq,
    mul_le_mul_of_nonneg_left a3 (sub_nonneg.2 hππ)]

theorem carried_sub (t s k m b : ℝ) :
    t * (k + m) - (m * (1 + b) + t * (1 - s) * k) = t * s * k - m * (1 + b - t) := by ring

theorem carried_verified {s k m : ℝ} (hs : 0 < s) (hk : 0 < k) :
    m * (1 + 0) + 1 * (1 - s) * k < 1 * (k + m) ∧ m * (1 - 1 + 0) = 0 := by
  constructor
  · nlinarith
  · ring

theorem carried_ban {t s k m b : ℝ} (h : t * s * k ≤ m * (1 + b - t)) :
    t * (k + m) ≤ m * (1 + b) + t * (1 - s) * k := by
  have := carried_sub t s k m b
  linarith

theorem withdraw_ban {t s k b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hk0 : 0 ≤ k)
    (hk1 : k ≤ 1) (hb : 0 ≤ b) : t * k ≤ t * ((1 - s) * k + 1) + (1 - t) + b := by
  have h1 : t * s * k ≤ 1 := by
    have : t * s ≤ 1 := by nlinarith
    nlinarith [mul_nonneg ht0 hs0]
  nlinarith

theorem quota_eventually_gt {a : ℕ → ℝ} {b q : ℝ} (ha : Tendsto a atTop atTop) (hb : 0 < b) (hq : q < 1) :
    ∀ᶠ T in atTop, q < a T / (a T + b) := by
  have hq1 : 0 < 1 - q := by linarith
  refine (ha.eventually_ge_atTop (max (q * b / (1 - q)) 0 + 1)).mono fun T hT => ?_
  have h0 : 0 < a T := by linarith [le_max_right (q * b / (1 - q)) 0]
  have h1 : q * b / (1 - q) < a T := by linarith [le_max_left (q * b / (1 - q)) 0]
  rw [div_lt_iff₀ hq1] at h1
  exact (Chooser.lt_ratio_iff (by linarith)).1 (by linarith)

theorem majority_void {a b : ℝ} (hb : 0 < b) (hab : b < a) : 1 / 2 < a / (a + b) :=
  (Chooser.half_lt_ratio_iff (by linarith)).2 hab

theorem unanimity_eventually {a : ℕ → ℝ} {b w Wc : ℝ} (ha : Tendsto a atTop atTop) (hw : 0 < w) :
    ∀ᶠ T in atTop, b * (Wc - w) ≤ a T * w := by
  refine (ha.eventually_ge_atTop (b * (Wc - w) / w)).mono fun T hT => ?_
  rwa [div_le_iff₀ hw] at hT

theorem quota_both {α β Sw : ℝ} (hS : 0 < Sw) (hαβ : 0 < α + β) : α * Sw / (α * Sw + β * Sw) = α / (α + β) := by
  have : α * Sw + β * Sw = (α + β) * Sw := by ring
  rw [this, mul_div_mul_right _ _ hS.ne']

theorem mix_lower {G R kM kY : ℝ} (hM : 0 < kM) (hY : 0 < kY) :
    G ^ 2 / (2 * (kM + kY)) ≤ R ^ 2 / (2 * kM) + (G - R) ^ 2 / (2 * kY) := by
  have h1 : kM ≠ 0 := hM.ne'
  have h2 : kY ≠ 0 := hY.ne'
  have h3 : kM + kY ≠ 0 := (by linarith : (0:ℝ) < kM + kY).ne'
  have key : R ^ 2 / (2 * kM) + (G - R) ^ 2 / (2 * kY) - G ^ 2 / (2 * (kM + kY)) =
      (R * kY - (G - R) * kM) ^ 2 / (2 * kM * kY * (kM + kY)) := by
    field_simp
    ring
  have : 0 ≤ (R * kY - (G - R) * kM) ^ 2 / (2 * kM * kY * (kM + kY)) :=
    div_nonneg (sq_nonneg _) (mul_pos (mul_pos (mul_pos two_pos hM) hY) (by linarith)).le
  linarith

theorem ban_excess {G kM kY : ℝ} (hM : 0 < kM) (hY : 0 < kY) :
    G ^ 2 / (2 * kY) - G ^ 2 / (2 * (kM + kY)) = G ^ 2 * kM / (2 * kY * (kM + kY)) := by
  have h2 : kY ≠ 0 := hY.ne'
  have h3 : kM + kY ≠ 0 := (by linarith : (0:ℝ) < kM + kY).ne'
  field_simp
  ring

theorem ban_better_iff {G kM kY b : ℝ} (hM : 0 < kM) (hY : 0 < kY) :
    G ^ 2 / (2 * kY) ≤ G ^ 2 / (2 * (kM + kY)) + b ^ 2 / 2 ↔ G ^ 2 * kM / (2 * kY * (kM + kY)) ≤ b ^ 2 / 2 := by
  rw [← ban_excess hM hY]
  constructor <;> intro h <;> linarith

theorem chamber_pos_iff {m g p H L δ : ℝ} (hp : 0 < p) :
    0 < m * p * (1 - p) * H - g * p * L - δ ↔ g * L + δ / p < m * (1 - p) * H := by
  have e : m * p * (1 - p) * H - g * p * L - δ = p * (m * (1 - p) * H - g * L) - δ := by ring
  rw [e]
  constructor
  · intro h
    have : δ / p < m * (1 - p) * H - g * L := by rw [div_lt_iff₀ hp]; linarith
    linarith
  · intro h
    have : δ / p < m * (1 - p) * H - g * L := by linarith
    rw [div_lt_iff₀ hp] at this
    linarith

section Board

variable {W : World} {C : Contract W}

theorem board_beside_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {r0 r2 : ℝ} (hr : r2 ≤ r0)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = r0 * case b ∧ Courts.mass C R.wrong' b = r2 * case b)
    (hk : R.burden < ∑ b ∈ R.parties, C.chance b * R.L b * ((r0 - r2) * case b)) : C.Superior l' l :=
  SettledFamilies.record_duty_superior R hp (fun b => (r0 - r2) * case b)
    (fun b hb => by rw [(h b hb).1, (h b hb).2]; ring)
    (fun b hb => mul_nonneg (by linarith) (hc b hb)) hk

end Board

open Classical in

noncomputable def fruitsSoc (keep g qL S H y : ℝ) : ℝ :=
  if qL * S < g * keep then y * keep - H else 0

theorem fruits_idle {g qE qL S H y : ℝ} (hqE : 0 ≤ qE) (hg0 : 0 ≤ g) (hdet : g ≤ qL * S) :
    fruitsSoc (1 - qE) g qL S H y = fruitsSoc 1 g qL S H y := by
  unfold fruitsSoc
  rw [if_neg (by nlinarith), if_neg (by linarith)]

theorem fruits_deters {g qE qL S H y : ℝ} (hfail : qL * S < g) (hdet : g * (1 - qE) ≤ qL * S) :
    fruitsSoc (1 - qE) g qL S H y - fruitsSoc 1 g qL S H y = H - y := by
  unfold fruitsSoc
  rw [if_neg (not_lt.2 hdet), if_pos (by linarith)]
  ring

theorem fruits_costs {g qE qL S H y : ℝ} (hqE : 0 ≤ qE) (hg0 : 0 ≤ g) (hboth : qL * S < g * (1 - qE)) :
    fruitsSoc (1 - qE) g qL S H y - fruitsSoc 1 g qL S H y = -(qE * y) := by
  unfold fruitsSoc
  rw [if_pos hboth, if_pos (by nlinarith)]
  ring

theorem fruits_independent {qE qL S H y : ℝ} (hqE : 0 ≤ qE) (hL : 0 ≤ qL * S) :
    fruitsSoc (1 - qE) 0 qL S H y = fruitsSoc 1 0 qL S H y :=
  fruits_idle hqE le_rfl hL

theorem examined_prefers {φ : ℝ → ℝ} (hφ : Chooser φ) {w p m r H Sc : ℝ} (hpm : 0 ≤ p * m) (hH : 0 ≤ H)
    (hHS : H ≤ Sc) (hexp : p * m * H ≤ r * Sc) :
    r * φ (w - Sc) + (1 - r) * φ w ≤ p * m * φ (w - H) + (1 - p * m) * φ w :=
  twoPoint_prefers hφ hpm hH hHS hexp

theorem ban_cautious_of_deeper {w p m r H Sc : ℝ} (hpm : 0 < p * m) (hS : 0 ≤ Sc) (hHS : Sc < H) :
    p * m * min (w - H) (w - Sc) + (1 - p * m) * min w (w - Sc) <
      r * min (w - Sc) (w - Sc) + (1 - r) * min w (w - Sc) :=
  twoPoint_cautious hpm hS hHS

def Admitted (q H v₀ v p e : ℝ) : Prop := v₀ + v * (p + e) < q * H

theorem admitted_mono {q H v₀ v p e q' H' v₀' : ℝ} (h : Admitted q H v₀ v p e) (hqH : q * H ≤ q' * H')
    (hv : v₀' ≤ v₀) : Admitted q' H' v₀' v p e := by
  unfold Admitted at *
  linarith

end ConstFamiliesII
end Lex
