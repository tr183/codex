import Lex.LossForLoss

namespace Lex.PaidInstead

open Finset Contract FiniteLots

theorem share_iff {q a b c h : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hc : 0 ≤ c) (hh : 0 ≤ h) (high : b ≤ a) :
    (∀ φ, Chooser φ → φ a - φ (a - c) ≤ q * (φ b - φ (b - h))) ↔ c ≤ q * h := by
  rcases hc.lt_or_eq with hc | rfl
  · have k := LossForLoss.loss_iff (p := 1) (a := a) (b := b) one_pos h0 hc hh
    simp only [one_mul] at k
    rw [k]
    refine ⟨fun H => H.2.1, fun H => ⟨?_, H, H.trans (mul_le_mul_of_nonneg_left (by linarith) h0)⟩⟩
    linarith [mul_le_mul_of_nonneg_right h1 hh]
  · refine iff_of_true (fun φ hφ => ?_) (mul_nonneg h0 hh)
    rw [sub_zero, sub_self]
    exact mul_nonneg h0 (sub_nonneg.2 (hφ.1 (by linarith)))

section Many

variable {ι : Type*} {J : Finset ι} {w y t : ι → ℝ} {p a b c h : ℝ}

theorem many_payers_iff (hw : ∀ j ∈ J, 0 ≤ w j) (ht : ∀ j ∈ J, 0 ≤ t j) (hh : 0 < h)
    (high : ∀ j ∈ J, b ≤ y j ∧ b - h ≤ y j - t j) :
    (∀ φ, Chooser φ → ∑ j ∈ J, w j * (φ (y j) - φ (y j - t j)) ≤ p * (φ b - φ (b - h))) ↔
      ∑ j ∈ J, w j * t j ≤ p * h := by
  constructor
  · intro H; simpa using H id chooser_id
  · intro H φ hφ
    have hr : 0 ≤ φ b - φ (b - h) := sub_nonneg.2 (hφ.1 (by linarith))
    have h1 : h * ∑ j ∈ J, w j * (φ (y j) - φ (y j - t j)) ≤ (∑ j ∈ J, w j * t j) * (φ b - φ (b - h)) := by
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun j hj => ?_
      have hch : h * (φ (y j) - φ (y j - t j)) ≤ t j * (φ b - φ (b - h)) := by
        rcases (ht j hj).lt_or_eq with htj | htj
        · exact DueProcess.chord_le hφ hh htj (high j hj).2 (high j hj).1
        · rw [← htj, sub_zero, sub_self, mul_zero, zero_mul]
      calc h * (w j * (φ (y j) - φ (y j - t j))) = w j * (h * (φ (y j) - φ (y j - t j))) := by ring
        _ ≤ w j * (t j * (φ b - φ (b - h))) := mul_le_mul_of_nonneg_left hch (hw j hj)
        _ = _ := by ring
    have h2 := h1.trans (mul_le_mul_of_nonneg_right H hr)
    refine le_of_mul_le_mul_left (h2.trans_eq ?_) hh
    ring

theorem many_spared_iff (hw : ∀ j ∈ J, 0 ≤ w j) (ht : ∀ j ∈ J, 0 ≤ t j) (hc : 0 < c) (high : ∀ j ∈ J, y j ≤ a - c) :
    (∀ φ, Chooser φ → p * (φ a - φ (a - c)) ≤ ∑ j ∈ J, w j * (φ (y j) - φ (y j - t j))) ↔
      p * c ≤ ∑ j ∈ J, w j * t j := by
  constructor
  · intro H; simpa using H id chooser_id
  · intro H φ hφ
    have hr : 0 ≤ φ a - φ (a - c) := sub_nonneg.2 (hφ.1 (by linarith))
    have h1 : (∑ j ∈ J, w j * t j) * (φ a - φ (a - c)) ≤ c * ∑ j ∈ J, w j * (φ (y j) - φ (y j - t j)) := by
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun j hj => ?_
      have hch : t j * (φ a - φ (a - c)) ≤ c * (φ (y j) - φ (y j - t j)) := by
        rcases (ht j hj).lt_or_eq with htj | htj
        · exact DueProcess.chord_le hφ htj hc (by linarith [high j hj]) (by linarith [high j hj])
        · rw [← htj, sub_zero, sub_self, mul_zero, zero_mul]
      calc w j * t j * (φ a - φ (a - c)) = w j * (t j * (φ a - φ (a - c))) := by ring
        _ ≤ w j * (c * (φ (y j) - φ (y j - t j))) := mul_le_mul_of_nonneg_left hch (hw j hj)
        _ = _ := by ring
    have h2 := (mul_le_mul_of_nonneg_right H hr).trans h1
    refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ h2) hc
    ring

end Many

section Dying

variable {e a d c x : ℝ}

theorem measure_with_relief_iff (h0 : 0 ≤ e) (h1 : e ≤ 1) (hda : d ≤ a) (hc : 0 ≤ c) (high : a ≤ x) :
    (∀ φ, Chooser φ → e * φ d + φ x ≤ e * φ a + φ (x - c)) ↔ c ≤ e * (a - d) := by
  have h := share_iff (a := x) (b := a) (c := c) (h := a - d) h0 h1 hc (sub_nonneg.2 hda) high
  rw [sub_sub_cancel] at h
  rw [← h]
  refine forall₂_congr fun φ _ => ?_
  constructor <;> intro H <;> linarith

theorem wait_without_relief_refused {m : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (hda : d ≤ a) (hm : 0 < m) :
    ¬ ∀ φ, Chooser φ → e * φ d + (1 - e) * φ d ≤ e * φ a + (1 - e) * φ (d - m) := by
  have h := LossForLoss.refused_of_low (p := 1 - e) (q := e) (a := d) (b := a) (c := m) (h := a - d) (by linarith) h0 hm
    (sub_nonneg.2 hda) (by linarith)
  rw [sub_sub_cancel] at h
  exact fun H => h fun φ hφ => by linarith [H φ hφ]

end Dying

section Ward

variable {ε k u d w c x : ℝ}

theorem bar_with_relief_iff (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hk : 0 ≤ k) (hu : d ≤ u) (high : d + k * (u - d) ≤ x - w) :
    (∀ φ, Chooser φ → ε * φ d + φ (x - w) ≤ ε * φ (d + k * (u - d)) + φ (x - c)) ↔ c ≤ ε * (k * (u - d)) + w := by
  have hku := mul_nonneg hk (sub_nonneg.2 hu)
  have hform : (∀ φ, Chooser φ → ε * φ d + φ (x - w) ≤ ε * φ (d + k * (u - d)) + φ (x - c)) ↔
      ∀ φ, Chooser φ → φ (x - w) - φ (x - w - (c - w)) ≤
        ε * (φ (d + k * (u - d)) - φ (d + k * (u - d) - k * (u - d))) := by
    refine forall₂_congr fun φ _ => ?_
    rw [add_sub_cancel_right, show x - w - (c - w) = x - c by ring]
    constructor <;> intro H <;> linarith
  rw [hform]
  rcases le_total w c with h | h
  · rw [share_iff hε hε1 (sub_nonneg.2 h) hku high]
    constructor <;> intro H <;> linarith
  · refine iff_of_true (fun φ hφ => ?_) (by linarith [mul_nonneg hε hku])
    have h1 : φ (x - w) ≤ φ (x - w - (c - w)) := hφ.1 (by linarith)
    have h2 := mul_nonneg hε (sub_nonneg.2 (hφ.1 (by linarith : d + k * (u - d) - k * (u - d) ≤ d + k * (u - d))))
    linarith

theorem power_not_preferred (hε : 0 < ε) (hk : 0 < k) (hu : d < u) (hx : d < x - c) :
    ¬ ∀ φ, Chooser φ → ε * φ (d + k * (u - d)) + φ (x - c) ≤ ε * φ d + φ (x - w) := by
  intro H
  have hku := mul_pos hk (sub_pos.2 hu)
  have h1 := H _ (chooser_min (min (d + k * (u - d)) (x - c)))
  have hm : d < min (d + k * (u - d)) (x - c) := lt_min (by linarith) hx
  rw [min_eq_right (min_le_left _ _), min_eq_right (min_le_right _ _), min_eq_left hm.le] at h1
  linarith [min_le_right (x - w) (min (d + k * (u - d)) (x - c)), mul_lt_mul_of_pos_left hm hε]

end Ward

theorem pause_total_iff {f g κ x : ℝ} : x ≤ (1 - f) * (x + g) + f * (x - κ) ↔ f * κ ≤ (1 - f) * g := by
  constructor <;> intro H <;> linarith

theorem pause_iff {f g κ x z : ℝ} (hf : 0 < f) (hf1 : f ≤ 1) (hg : 0 ≤ g) (hκ : 0 < κ) (high : z + g ≤ x) :
    (∀ φ, Chooser φ → (1 - f) * φ z + f * φ x ≤ (1 - f) * φ (z + g) + f * φ (x - κ)) ↔
      z ≤ x - κ ∧ f * κ ≤ (1 - f) * g := by
  have h := LossForLoss.loss_iff (p := f) (q := 1 - f) (a := x) (b := z + g) (c := κ) (h := g) hf (by linarith) hκ hg
  rw [add_sub_cancel_right] at h
  rw [show (∀ φ, Chooser φ → (1 - f) * φ z + f * φ x ≤ (1 - f) * φ (z + g) + f * φ (x - κ)) ↔
    ∀ φ, Chooser φ → f * (φ x - φ (x - κ)) ≤ (1 - f) * (φ (z + g) - φ z) from
      forall₂_congr fun φ _ => by constructor <;> intro H <;> linarith, h]
  refine ⟨fun H => ⟨H.1, H.2.1⟩, fun H => ⟨H.1, H.2, H.2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem support_not_beaten {a g l x : ℝ} (hg : 0 < g) (hx : a < x - l) :
    ¬ ∀ φ, Chooser φ → φ (a + g) + φ (x - l) ≤ φ a + φ x := by
  intro H
  have h1 := H _ (chooser_min (min (a + g) (x - l)))
  have hm : a < min (a + g) (x - l) := lt_min (by linarith) hx
  rw [min_eq_right (min_le_left _ _), min_eq_right (min_le_right _ _), min_eq_left hm.le] at h1
  linarith [min_le_right x (min (a + g) (x - l))]

section Withdrawn

variable {x d : ℝ}

theorem withdrawn_iff {y G : ℝ} (hd : d ≤ x) (hG : 0 < G) :
    (∀ φ, Chooser φ → φ d + φ (y + G) ≤ φ x + φ y) ↔ d ≤ y ∧ G ≤ x - d := by
  have h := LossForLoss.loss_iff (p := 1) (q := 1) (a := y + G) (b := x) (c := G) (h := x - d) one_pos zero_le_one hG
    (sub_nonneg.2 hd)
  simp only [one_mul, sub_sub_cancel, add_sub_cancel_right] at h
  rw [show (∀ φ, Chooser φ → φ d + φ (y + G) ≤ φ x + φ y) ↔ ∀ φ, Chooser φ → φ (y + G) - φ y ≤ φ x - φ d from
      forall₂_congr fun φ _ => by constructor <;> intro H <;> linarith, h]
  exact ⟨fun H => ⟨H.1, H.2.1⟩, fun H => ⟨H.1, H.2, by linarith [H.1]⟩⟩

theorem withdrawn_many_iff {ι : Type*} {J : Finset ι} {y G : ι → ℝ} (hd : d < x) (hG : ∀ j ∈ J, 0 ≤ G j)
    (high : ∀ j ∈ J, d ≤ y j ∧ x ≤ y j + G j) :
    (∀ φ, Chooser φ → φ d + ∑ j ∈ J, φ (y j + G j) ≤ φ x + ∑ j ∈ J, φ (y j)) ↔ ∑ j ∈ J, G j ≤ x - d := by
  have h := many_payers_iff (J := J) (w := fun _ => 1) (y := fun j => y j + G j) (t := G) (p := 1) (b := x) (h := x - d)
    (fun _ _ => zero_le_one) hG (sub_pos.2 hd) fun j hj => ⟨(high j hj).2, by linarith [(high j hj).1]⟩
  simp only [one_mul, sub_sub_cancel, add_sub_cancel_right] at h
  rw [← h]
  refine forall₂_congr fun φ _ => ?_
  rw [sum_sub_distrib]
  constructor <;> intro H <;> linarith

theorem withdrawn_several_fails : ¬ ∀ φ, Chooser φ → φ 0 + ∑ _j : Fin 3, φ (0 + 3) ≤ φ 10 + ∑ _j : Fin 3, φ 0 := by
  intro H
  have h := H _ (chooser_min 3)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h

end Withdrawn

section Lots

variable {ι : Type*} {M : Finset ι} {p Δ : ι → ℝ}

theorem lots_ban_iff (hp : ∀ m ∈ M, 0 ≤ p m) (h1 : ∑ m ∈ M, p m = 1) (x : ℝ) :
    (∀ φ, Chooser φ → ∑ m ∈ M, p m * φ (x + Δ m) ≤ φ x) ↔ ∑ m ∈ M, p m * Δ m ≤ 0 := by
  have e : ∑ m ∈ M, p m * (x + Δ m) = x + ∑ m ∈ M, p m * Δ m := by
    simp only [mul_add, sum_add_distrib]; rw [← sum_mul, h1, one_mul]
  constructor
  · intro H
    have := H id chooser_id
    simp only [id] at this
    rw [e] at this
    linarith
  · intro H φ hφ
    have hJ := hφ.2.le_map_sum (t := M) (w := p) (p := fun m => x + Δ m) hp h1 fun _ _ => Set.mem_univ _
    simp only [smul_eq_mul] at hJ
    rw [e] at hJ
    exact hJ.trans (hφ.1 (by linarith))

theorem lots_permission_iff (hp : ∀ m ∈ M, 0 < p m) (h1 : ∑ m ∈ M, p m = 1) (x : ℝ) :
    (∀ φ, Chooser φ → φ x ≤ ∑ m ∈ M, p m * φ (x + Δ m)) ↔ ∀ m ∈ M, 0 ≤ Δ m := by
  have e : ∀ c : ℝ, ∑ m ∈ M, p m * c = c := fun c => by rw [← sum_mul, h1, one_mul]
  constructor
  · intro H m hm
    by_contra hn
    rw [not_le] at hn
    have h2 := H _ (chooser_min x)
    rw [min_self] at h2
    have h3 : ∑ m ∈ M, p m * min (x + Δ m) x < ∑ m ∈ M, p m * x :=
      sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (min_le_right _ _) (hp i hi).le)
        ⟨m, hm, mul_lt_mul_of_pos_left ((min_le_left _ _).trans_lt (by linarith)) (hp m hm)⟩
    rw [e] at h3
    linarith
  · intro H φ hφ
    calc φ x = ∑ m ∈ M, p m * φ x := (e _).symm
      _ ≤ _ := sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hφ.1 (by linarith [H m hm])) (hp m hm).le

end Lots

example : ∀ φ, Chooser φ → 1 / 11 * φ 0 + φ 50 ≤ 1 / 11 * φ 30 + φ (50 - 2) :=
  (measure_with_relief_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : ¬ ∀ φ, Chooser φ → 3 / 4 * φ 0 + (1 - 3 / 4) * φ 0 ≤ 3 / 4 * φ 30 + (1 - 3 / 4) * φ (0 - 1) :=
  wait_without_relief_refused (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (∀ φ, Chooser φ → 1 / 10 * φ 0 + φ (50 - 1) ≤ 1 / 10 * φ (0 + 1 / 2 * (40 - 0)) + φ (50 - 3)) ∧
    (¬ ∀ φ, Chooser φ → 1 / 10 * φ 0 + φ (50 - 1) ≤ 1 / 10 * φ (0 + 1 / 2 * (40 - 0)) + φ (50 - 5)) ∧
    ¬ ∀ φ, Chooser φ → 1 / 10 * φ (0 + 1 / 2 * (40 - 0)) + φ (50 - 5) ≤ 1 / 10 * φ 0 + φ (50 - 1) :=
  ⟨(bar_with_relief_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    fun H => absurd ((bar_with_relief_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 H)
      (by norm_num),
    power_not_preferred (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

example : ∀ φ, Chooser φ → (1 - 995 / 1000) * φ 0 + 995 / 1000 * φ 40 ≤
    (1 - 995 / 1000) * φ (0 + 20) + 995 / 1000 * φ (40 - 1 / 12) :=
  (pause_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩

example : ¬ ∀ φ, Chooser φ → φ (4 + 1) + φ (10 - 3) ≤ φ 4 + φ 10 := support_not_beaten (by norm_num) (by norm_num)

example : (∀ φ, Chooser φ → φ 0 + φ (2 + 6) ≤ φ 10 + φ 2) ∧
    ∀ φ, Chooser φ → φ 0 + ∑ j : Fin 2, φ ((![8, 9] : Fin 2 → ℝ) j + (![4, 5] : Fin 2 → ℝ) j) ≤
      φ 10 + ∑ j : Fin 2, φ ((![8, 9] : Fin 2 → ℝ) j) :=
  ⟨(withdrawn_iff (by norm_num) (by norm_num)).2 (by norm_num),
    (withdrawn_many_iff (J := univ) (by norm_num) (fun j _ => by fin_cases j <;> norm_num)
      fun j _ => by fin_cases j <;> norm_num).2 (by norm_num [Fin.sum_univ_two])⟩

example : (¬ ∀ φ, Chooser φ → ∑ m : Fin 2, 1 / 2 * φ (5 + (![3, -1] : Fin 2 → ℝ) m) ≤ φ 5) ∧
    ¬ ∀ φ, Chooser φ → φ 5 ≤ ∑ m : Fin 2, 1 / 2 * φ (5 + (![3, -1] : Fin 2 → ℝ) m) :=
  ⟨fun H => absurd ((lots_ban_iff (M := univ) (fun _ _ => by norm_num) (by norm_num) 5).1 H)
    (by norm_num [Fin.sum_univ_two]),
    fun H => absurd ((lots_permission_iff (M := univ) (fun _ _ => by norm_num) (by norm_num) 5).1 H 1 (mem_univ _))
      (by norm_num)⟩

example : ∀ φ, Chooser φ → 1 * (φ 10 - φ (10 - 3)) ≤ ∑ j : Fin 3, 1 * (φ (![7, 5, 0] j) - φ (![7, 5, 0] j - 1)) :=
  (many_spared_iff (J := univ) (w := fun _ => 1) (y := ![7, 5, 0]) (t := fun _ => 1) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (by norm_num) (fun j _ => by fin_cases j <;> norm_num)).2 (by norm_num)

example : (30 : ℝ) ≤ (1 - 1 / 6) * (30 + 2) + 1 / 6 * (30 - 10) := pause_total_iff.2 (by norm_num)

end Lex.PaidInstead
