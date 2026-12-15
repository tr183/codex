import Lex.ResidueRules
import Lex.Step1DefaultsB
import Lex.General.Thresholds

open Finset Filter

namespace Lex.AnimalsII

theorem incr_anti {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {u v h : ℝ} (huv : u ≤ v) (hh : 0 ≤ h) :
    φ v + φ (u - h) ≤ φ u + φ (v - h) := by
  rcases hh.eq_or_lt with rfl | hpos
  · simp only [sub_zero]; linarith
  have := Chooser.secant_le_of_concave hφ (x₁ := u - h) (y₁ := u) (x₂ := v - h) (y₂ := v) (by linarith)
    (by linarith) (by linarith) huv
  rw [show u - (u - h) = h by ring, show v - (v - h) = h by ring] at this
  linarith [le_of_mul_le_mul_right this hpos]

theorem chord_short {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {c k m : ℝ} (hk : 0 ≤ k) (hkm : k ≤ m) :
    m * (φ c - φ (c - k)) ≤ k * (φ c - φ (c - m)) := by
  have := Chooser.secant_le'_of_concave hφ (x₁ := c - m) (y₁ := c) (x₂ := c - k) (y₂ := c) (by linarith)
    (by linarith) (by linarith) le_rfl
  rw [show c - (c - m) = m by ring, show c - (c - k) = k by ring] at this
  linarith

def banV (a b c L : ℝ) (φ : ℝ → ℝ) : ℝ := a * φ (c - L) + b * φ c

def permV (a b c e : ℝ) (φ : ℝ → ℝ) : ℝ := a * φ c + b * φ (c - e)

theorem perm_prefers {a b c L e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (heL : e ≤ L) (hL : 0 < L) (hw : b * e ≤ a * L)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : banV a b c L φ ≤ permV a b c e φ := by
  unfold banV permV
  exact Step1Veiled.two_point_le hφ he heL hL hb hw

theorem ban_prefers {a b c L e : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hLe : L ≤ e) (he : 0 < e) (hw : a * L ≤ b * e)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : permV a b c e φ ≤ banV a b c L φ := by
  unfold banV permV
  have := Step1Veiled.two_point_le hφ (c := c) hL hLe he ha hw
  linarith

theorem perm_iff {a b c L e : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (he : 0 < e) :
    (∀ φ, Chooser φ → banV a b c L φ ≤ permV a b c e φ) ↔ e ≤ L ∧ b * e ≤ a * L :=
  General.Thresholds.le_iff_of_drops_pos (w := c) hb ha.le he.le hL.le fun φ => by unfold banV permV; ring

theorem ban_iff {a b c L e : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (he : 0 < e) :
    (∀ φ, Chooser φ → permV a b c e φ ≤ banV a b c L φ) ↔ L ≤ e ∧ a * L ≤ b * e :=
  General.Thresholds.le_iff_of_drops_pos (w := c) ha hb.le hL.le he.le fun φ => by unfold banV permV; ring

theorem split_iff {a b c L e : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (he : 0 < e) :
    (¬ (∀ φ, Chooser φ → banV a b c L φ ≤ permV a b c e φ) ∧
      ¬ (∀ φ, Chooser φ → permV a b c e φ ≤ banV a b c L φ)) ↔
      (e < L ∧ a * L < b * e) ∨ (L < e ∧ b * e < a * L) := by
  rw [perm_iff ha hb hL he, ban_iff ha hb hL he]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy e L with hlt | heq | hgt
    · left; refine ⟨hlt, ?_⟩; by_contra hc; push Not at hc; exact h1 ⟨hlt.le, hc⟩
    · subst heq
      rcases le_total (b * e) (a * e) with hc | hc
      · exact absurd ⟨le_rfl, hc⟩ h1
      · exact absurd ⟨le_rfl, hc⟩ h2
    · right; refine ⟨hgt, ?_⟩; by_contra hc; push Not at hc; exact h2 ⟨hgt.le, hc⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨fun h => by linarith [h.2], fun h => by linarith [h.1]⟩
    · exact ⟨fun h => by linarith [h.1], fun h => by linarith [h.2]⟩

theorem perm_of_counts {a b c L e : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (he : 0 ≤ e) (heL : e ≤ L) (hL : 0 < L)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : banV a b c L φ ≤ permV a b c e φ :=
  perm_prefers hb he heL hL (by nlinarith) hφ

theorem perm_of_numbers {Nh Na α c L e : ℝ} (hNa : 0 ≤ Na) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hN : Na ≤ Nh)
    (he : 0 ≤ e) (heL : e ≤ L) (hL : 0 < L) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    banV Nh (α * Na) c L φ ≤ permV Nh (α * Na) c e φ :=
  perm_of_counts (mul_nonneg hα0 hNa) (by nlinarith) he heL hL hφ

theorem aw_ban_eq (M : Step1DefaultsB.AWData) (φ : ℝ → ℝ) :
    Suffering.val M.spec φ true = 2 * banV 1 M.α M.g M.h φ := by
  rw [Step1DefaultsB.AWData.val_true]; unfold banV; ring

theorem aw_perm_eq (M : Step1DefaultsB.AWData) (φ : ℝ → ℝ) :
    Suffering.val M.spec φ false = 2 * permV 1 M.α M.g M.e φ := by
  rw [Step1DefaultsB.AWData.val_false]; unfold permV; ring

theorem level_spread {ι : Type*} [Fintype ι] (p x d : ι → ℝ) (hp : ∀ i, 0 ≤ p i) {c m : ℝ} (hm : 0 < m)
    (hlose : ∀ i, d i < 0 → x i ≤ c ∧ m ≤ - d i) (hgain : ∀ i, 0 < d i → c ≤ x i + d i ∧ d i ≤ m)
    (hsum : ∑ i, p i * d i ≤ 0) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ i, p i * φ (x i + d i) ≤ ∑ i, p i * φ (x i) := by
  set D := φ c - φ (c - m) with hD
  have hD0 : 0 ≤ D := sub_nonneg.2 (hφ.1 (by linarith))
  have key : ∀ i, m * (φ (x i + d i) - φ (x i)) ≤ D * d i := by
    intro i
    rcases lt_trichotomy (d i) 0 with hneg | hz | hpos
    · obtain ⟨hx, hl⟩ := hlose i hneg
      have h1 := incr_anti hφ.2 (u := x i) (v := c) (h := - d i) hx (by linarith)
      have h2 := chord_short hφ.2 (c := c) (k := m) (m := - d i) hm.le hl
      have e : x i - - d i = x i + d i := by ring
      rw [e] at h1
      have e2 : c - - d i = c + d i := by ring
      rw [e2] at h1 h2
      nlinarith
    · rw [hz]; simp
    · obtain ⟨hy, hg⟩ := hgain i hpos
      have h1 := incr_anti hφ.2 (u := c) (v := x i + d i) (h := d i) hy hpos.le
      have h2 := chord_short hφ.2 (c := c) (k := d i) (m := m) hpos.le hg
      have e : x i + d i - d i = x i := by ring
      rw [e] at h1
      nlinarith
  have hsum' : m * ∑ i, p i * (φ (x i + d i) - φ (x i)) ≤ D * ∑ i, p i * d i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [key i, hp i]
  have : ∑ i, p i * (φ (x i + d i) - φ (x i)) ≤ 0 := by
    have : m * ∑ i, p i * (φ (x i + d i) - φ (x i)) ≤ 0 := hsum'.trans (mul_nonpos_of_nonneg_of_nonpos hD0 hsum)
    by_contra hc; push Not at hc; nlinarith
  have e : ∑ i, p i * (φ (x i + d i) - φ (x i)) = ∑ i, p i * φ (x i + d i) - ∑ i, p i * φ (x i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  linarith

def banL (a b x y L : ℝ) (φ : ℝ → ℝ) : ℝ := a * φ (x - L) + b * φ y

def permL (a b x y e : ℝ) (φ : ℝ → ℝ) : ℝ := a * φ x + b * φ (y - e)

theorem sf_le {a b x y L e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) (he : 0 ≤ e) (hbot : x - L ≤ y - e)
    (hmean : b * e ≤ a * L) (hgap : x ≤ y ∨ b * e ≤ a * (y - x + L)) (t : ℝ) :
    a * max (t - x) 0 + b * max (t - (y - e)) 0 ≤ a * max (t - (x - L)) 0 + b * max (t - y) 0 := by
  have hB : max (t - (y - e)) 0 ≤ max (t - y) 0 + e :=
    max_le (by linarith [le_max_left (t - y) 0]) (by linarith [le_max_right (t - y) 0])
  have hA : t - (x - L) ≤ max (t - (x - L)) 0 := le_max_left _ _
  have hA0 : 0 ≤ max (t - (x - L)) 0 := le_max_right _ _
  have hY0 : 0 ≤ max (t - y) 0 := le_max_right _ _
  rcases le_total t (y - e) with h1 | h1
  ·
    rw [max_eq_right (by linarith : t - (y - e) ≤ 0), max_eq_right (by linarith : t - y ≤ 0)]
    have : max (t - x) 0 ≤ max (t - (x - L)) 0 := max_le_max (by linarith) le_rfl
    nlinarith [mul_le_mul_of_nonneg_left this ha]
  rcases le_total x t with h2 | h2
  ·
    rw [max_eq_left (by linarith : 0 ≤ t - x), max_eq_left (by linarith : 0 ≤ t - (x - L))]
    nlinarith [mul_le_mul_of_nonneg_left hB hb]

  rw [max_eq_right (by linarith : t - x ≤ 0), max_eq_left (by linarith : 0 ≤ t - (y - e))]
  have hAa : a * (t - (x - L)) ≤ a * max (t - (x - L)) 0 := mul_le_mul_of_nonneg_left hA ha
  rcases le_total y t with h3 | h3
  · rw [max_eq_left (by linarith : 0 ≤ t - y)]
    rcases hgap with hg | hg
    · nlinarith [hAa, mul_nonneg ha (sub_nonneg.2 (show x ≤ t by linarith))]
    · nlinarith [mul_le_mul_of_nonneg_left (show y - x + L ≤ t - (x - L) by linarith) ha]
  · rw [max_eq_right (by linarith : t - y ≤ 0)]

    set u := t - (y - e) with hu
    have hu0 : 0 ≤ u := by linarith
    rcases le_total x y with hxy | hxy
    ·
      have hU : u ≤ x - y + e := by linarith
      have f0 : 0 ≤ a * (y - e - (x - L)) := mul_nonneg ha (by linarith)
      have fU : b * (x - y + e) ≤ a * L := by nlinarith [mul_le_mul_of_nonneg_left (show x - y + e ≤ e by linarith) hb]
      have key : (x - y + e) * (b * u) ≤ (x - y + e) * (a * (t - (x - L))) := by
        have e1 : a * (t - (x - L)) = a * u + a * (y - e - (x - L)) := by rw [hu]; ring
        rw [e1]
        nlinarith [mul_nonneg (sub_nonneg.2 hU) f0, mul_nonneg hu0 (sub_nonneg.2 fU), mul_nonneg hu0 f0]
      rcases eq_or_lt_of_le (show 0 ≤ x - y + e by linarith) with hz | hz
      · have : u = 0 := by linarith
        rw [this]; nlinarith [mul_nonneg ha hA0]
      · nlinarith [le_of_mul_le_mul_left key hz]
    ·
      have hU : u ≤ e := by linarith
      have f0 : 0 ≤ a * (y - e - (x - L)) := mul_nonneg ha (by linarith)
      have fU : b * e ≤ a * (y - x + L) := by
        rcases hgap with hg | hg
        · have : x = y := le_antisymm hg hxy
          rw [this]; simpa using hmean
        · exact hg
      have key : e * (b * u) ≤ e * (a * (t - (x - L))) := by
        have e1 : a * (t - (x - L)) = a * u + a * (y - e - (x - L)) := by rw [hu]; ring
        rw [e1]
        nlinarith [mul_nonneg (sub_nonneg.2 hU) f0, mul_nonneg hu0 (sub_nonneg.2 fU), mul_nonneg hu0 f0]
      rcases eq_or_lt_of_le he with hz | hz
      · have : u = 0 := by linarith
        rw [this]; nlinarith [mul_nonneg ha hA0]
      · nlinarith [le_of_mul_le_mul_left key hz]

theorem perm_levels {a b x y L e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) (he : 0 ≤ e) (hbot : x - L ≤ y - e) (hmean : b * e ≤ a * L)
    (hgap : x ≤ y ∨ b * e ≤ a * (y - x + L)) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    banL a b x y L φ ≤ permL a b x y e φ := by
  have hcrit := (Application.threshold_criterion (![a, b] : Fin 2 → ℝ) ![x, y - e] (![a, b] : Fin 2 → ℝ)
    ![x - L, y] rfl).2 (by
      intro t
      simp only [Application.shortfall, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [sf_le ha hb hL he hbot hmean hgap t])
  have := hcrit φ hφ
  simp only [Application.EV, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  unfold banL permL
  linarith

theorem cautious_bans_of_below {a b x y L e : ℝ} (hb : 0 < b) (he : 0 < e) (hL : 0 ≤ L)
    (hbelow : y - e < x - L) :
    permL a b x y e (fun z => min z (x - L)) < banL a b x y L (fun z => min z (x - L)) := by
  unfold permL banL
  beta_reduce
  rw [min_self, min_eq_left hbelow.le, min_eq_right (by linarith : x - L ≤ x)]
  rcases le_total y (x - L) with hy | hy
  · rw [min_eq_left hy]; nlinarith [mul_pos hb he]
  · rw [min_eq_right hy]; nlinarith [mul_lt_mul_of_pos_left hbelow hb]

theorem cautious_bans_of_gap {a b x y L e : ℝ} (hyx : y < x) (hbot : x - L ≤ y - e) (he : 0 ≤ e)
    (hgap : a * (y - x + L) < b * e) :
    permL a b x y e (fun z => min z y) < banL a b x y L (fun z => min z y) := by
  unfold permL banL
  beta_reduce
  rw [min_eq_right hyx.le, min_eq_left (by linarith : y - e ≤ y), min_eq_left (by linarith : x - L ≤ y), min_self]
  nlinarith

theorem perm_levels_of_counts {a b x y L e : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hL : 0 ≤ L) (he : 0 ≤ e) (hbot : x - L ≤ y - e)
    (hmean : b * e ≤ a * L) {φ : ℝ → ℝ} (hφ : Chooser φ) : banL a b x y L φ ≤ permL a b x y e φ :=
  perm_levels (hb.trans hba) hb hL he hbot hmean
    (Or.inr (by nlinarith [mul_le_mul_of_nonneg_right hba he, mul_le_mul_of_nonneg_left (show e ≤ y - x + L by linarith) (hb.trans hba)])) hφ

theorem banL_common (a b c L : ℝ) (φ : ℝ → ℝ) : banL a b c c L φ = banV a b c L φ := rfl

theorem permL_common (a b c e : ℝ) (φ : ℝ → ℝ) : permL a b c c e φ = permV a b c e φ := rfl

section Contract

variable {W : World} {C : Contract W}

structure UseV (C : Contract W) (lB lP : C.Law) (d : C.State → W.Being → ℝ) (c m : ℝ) : Prop where
  eq : ∀ s b, C.welfare lB s b = C.welfare lP s b + d s b
  m_pos : 0 < m
  lose : ∀ s b, d s b < 0 → C.welfare lP s b ≤ c ∧ m ≤ - d s b
  gain : ∀ s b, 0 < d s b → c ≤ C.welfare lB s b ∧ d s b ≤ m
  aggregate : ∀ᶠ T in atTop, ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * d s b < 0

theorem UseV.ban_rejected {lB lP : C.Law} {d : C.State → W.Being → ℝ} {c m : ℝ} (h : UseV C lB lP d c m) :
    RankedRules.Verdict C lP lB := by
  refine RankedRules.verdict_of_superior ⟨?_, id, chooser_id, ?_⟩
  · filter_upwards [h.aggregate] with T hT φ hφ
    rw [VeilAnimals.value_eq_EV, VeilAnimals.value_eq_EV]
    unfold Application.EV
    have hs : ∑ z : ↥(C.states ×ˢ W.upto T), C.prob z.1.1 * C.chance z.1.2 * d z.1.1 z.1.2 ≤ 0 := by
      rw [VeilAnimals.sum_pairs T fun s b => C.prob s * C.chance b * d s b]; exact hT.le
    have := level_spread (fun z : ↥(C.states ×ˢ W.upto T) => C.prob z.1.1 * C.chance z.1.2)
      (fun z => C.welfare lP z.1.1 z.1.2) (fun z => d z.1.1 z.1.2)
      (fun z => (mul_pos (C.prob_pos _) (C.chance_pos _)).le) h.m_pos
      (fun z hz => h.lose _ _ hz) (fun z hz => by rw [← h.eq]; exact h.gain _ _ hz) hs hφ
    convert this using 2 with z
    simp only [h.eq]
  · filter_upwards [h.aggregate] with T hT
    rw [VeilAnimals.value_eq_EV, VeilAnimals.value_eq_EV]
    unfold Application.EV
    have hs : ∑ z : ↥(C.states ×ˢ W.upto T), C.prob z.1.1 * C.chance z.1.2 * d z.1.1 z.1.2 < 0 := by
      rw [VeilAnimals.sum_pairs T fun s b => C.prob s * C.chance b * d s b]; exact hT
    have e : ∑ z : ↥(C.states ×ˢ W.upto T), C.prob z.1.1 * C.chance z.1.2 * id (C.welfare lB z.1.1 z.1.2) =
        ∑ z : ↥(C.states ×ˢ W.upto T), C.prob z.1.1 * C.chance z.1.2 * id (C.welfare lP z.1.1 z.1.2) +
        ∑ z : ↥(C.states ×ˢ W.upto T), C.prob z.1.1 * C.chance z.1.2 * d z.1.1 z.1.2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by simp only [id]; rw [h.eq]; ring
    rw [e]; linarith

def AWMV (C : Contract W) (totalBan : C.Law → Prop) : Prop :=
  ∀ l ∈ C.feasible, totalBan l → ∃ l' ∈ C.feasible, ¬ totalBan l' ∧
    ∃ (d : C.State → W.Being → ℝ) (c m : ℝ), UseV C l l' d c m

theorem limit_b_idle_veiled {totalBan : C.Law → Prop} (h : AWMV C totalBan) {l : C.Law} :
    C.JustifiedWithin {l | ¬ totalBan l} l ↔ C.Justified l ∧ ¬ totalBan l :=
  RankedRules.rule_idle fun l hl hS => by
    obtain ⟨l', hl', hn, d, c, m, hU⟩ := h l hl (not_not.1 hS)
    exact ⟨l', hl', hn, hU.ban_rejected⟩

end Contract

end Lex.AnimalsII
