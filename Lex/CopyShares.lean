import Lex.General.Thresholds

open Set

namespace Lex.CopyShares

open Lex

theorem copy_loss_eq {α β t : ℝ} (hα : α ≠ 0) : β * (1 - t) + t / α = β + (1 / α - β) * t := by
  field_simp
  ring

theorem deterrence_eq {α t : ℝ} (hα : α ≠ 0) : (1 - t) + α * (t / α) = 1 := by
  field_simp
  ring

theorem one_le_D_iff {α β : ℝ} (hα : 0 < α) : 1 ≤ 1 / α - β ↔ α * (1 + β) ≤ 1 := by
  rw [le_sub_iff_add_le, le_div_iff₀ hα]
  constructor <;> intro h <;> nlinarith

theorem D_pos_iff {α β : ℝ} (hα : 0 < α) : 0 < 1 / α - β ↔ α * β < 1 := by
  rw [sub_pos, lt_div_iff₀ hα]
  constructor <;> intro h <;> nlinarith

theorem min_neg (x y : ℝ) : min (-x) (-y) = -max x y := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_right (neg_le_neg h)]
  · rw [max_eq_left h, min_eq_left (neg_le_neg h)]

def Dom (x' y' x y : ℝ) : Prop :=
  max x' y' ≤ max x y ∧ x' + y' ≤ x + y ∧ (max x' y' < max x y ∨ x' + y' < x + y)

theorem dom_iff_choosers (x' y' x y : ℝ) :
    Dom x' y' x y ↔ (∀ φ : ℝ → ℝ, Chooser φ → φ (-x) + φ (-y) ≤ φ (-x') + φ (-y')) ∧
      ∃ φ : ℝ → ℝ, Chooser φ ∧ φ (-x) + φ (-y) < φ (-x') + φ (-y') := by
  have hw := Lex.General.Thresholds.pair_iff (a := -x) (b := -y) (a' := -x') (b' := -y')
  have hr := Lex.General.Thresholds.pair_iff (a := -x') (b := -y') (a' := -x) (b' := -y)
  rw [min_neg, min_neg] at hw hr
  have hs : (∃ φ : ℝ → ℝ, Chooser φ ∧ φ (-x) + φ (-y) < φ (-x') + φ (-y')) ↔
      ¬ (∀ φ : ℝ → ℝ, Chooser φ → φ (-x') + φ (-y') ≤ φ (-x) + φ (-y)) := by
    constructor
    · rintro ⟨φ, hφ, hlt⟩ h
      exact absurd (h φ hφ) (not_le.2 hlt)
    · intro h
      push Not at h
      exact h
  rw [hs, hw, hr]
  unfold Dom
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨by linarith, by linarith⟩, fun h45 => ?_⟩
    obtain ⟨h4, h5⟩ := h45
    rcases h3 with h3 | h3 <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨by linarith, by linarith, ?_⟩
    by_contra h4
    push Not at h4
    exact h3 ⟨by linarith [h4.1], by linarith [h4.2]⟩

def xN (t : ℝ) : ℝ := 1 - t

def y (β D t : ℝ) : ℝ := β + D * t

def SurvivesN (β D t : ℝ) : Prop :=
  t ∈ Icc (0 : ℝ) 1 ∧ ∀ t' ∈ Icc (0 : ℝ) 1, ¬ Dom (xN t') (y β D t') (xN t) (y β D t)

def SurvivesF (β D t : ℝ) : Prop :=
  t ∈ Icc (0 : ℝ) 1 ∧ ∀ t' ∈ Icc (0 : ℝ) 1, ¬ Dom 1 (y β D t') 1 (y β D t)

noncomputable def e (β D : ℝ) : ℝ := max 0 ((1 - β) / (1 + D))

section Meet

variable {β D : ℝ} (hβ : 0 ≤ β) (hD : 0 < D)
include hD

omit hD in
theorem e_nonneg : 0 ≤ e β D := le_max_left _ _

include hβ in
theorem e_lt_one : e β D < 1 := by
  unfold e
  refine max_lt one_pos ?_
  rw [div_lt_one (by linarith)]
  linarith

theorem e_pos {t : ℝ} (ht : 0 < t) (hte : t ≤ e β D) : β < 1 ∧ (1 + D) * e β D = 1 - β := by
  have hc : 0 < (1 - β) / (1 + D) := by
    by_contra hc
    push Not at hc
    have : e β D = 0 := max_eq_left hc
    linarith
  have hb : β < 1 := by
    by_contra hb
    push Not at hb
    have : (1 - β) / (1 + D) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨hb, ?_⟩
  have hne : (1 : ℝ) + D ≠ 0 := (show (0 : ℝ) < 1 + D by linarith).ne'
  unfold e
  rw [max_eq_right hc.le]
  field_simp

theorem x_ge_y {t : ℝ} (ht : 0 < t) (hte : t ≤ e β D) : y β D t ≤ xN t := by
  obtain ⟨-, he⟩ := e_pos hD ht hte
  have := mul_le_mul_of_nonneg_left hte (show 0 ≤ 1 + D by linarith)
  unfold y xN
  nlinarith

theorem y_ge_x {t : ℝ} (hte : e β D ≤ t) : xN t ≤ y β D t := by
  unfold y xN
  have ht0 : 0 ≤ t := e_nonneg.trans hte
  by_cases hb : β < 1
  · have hc : 0 ≤ (1 - β) / (1 + D) := div_nonneg (by linarith) (by linarith)
    have : (1 - β) / (1 + D) ≤ t := (le_max_right _ _).trans hte
    rw [div_le_iff₀ (by linarith)] at this
    nlinarith
  · push Not at hb
    nlinarith [mul_nonneg hD.le ht0]

theorem max_at_e : max (xN (e β D)) (y β D (e β D)) = y β D (e β D) :=
  max_eq_right (y_ge_x hD le_rfl)

theorem x_eq_y_at_e (hpos : 0 < e β D) : xN (e β D) = y β D (e β D) := by
  obtain ⟨-, he⟩ := e_pos hD hpos le_rfl
  unfold xN y
  linarith

end Meet

theorem fc_survives_iff {β D t : ℝ} (hD : 0 < D) : SurvivesF β D t ↔ t = 0 := by
  constructor
  · rintro ⟨ht, hs⟩
    by_contra h0
    have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
    have hDt := mul_pos hD htp
    refine hs 0 ⟨le_rfl, zero_le_one⟩ ⟨max_le_max le_rfl (by unfold y; linarith), by unfold y; linarith,
      Or.inr (by unfold y; linarith)⟩
  · rintro rfl
    refine ⟨⟨le_rfl, zero_le_one⟩, fun t' ht' ⟨_, h2, h3⟩ => ?_⟩
    unfold y at h2 h3
    have : t' ≤ 0 := by nlinarith
    have ht0 : t' = 0 := le_antisymm this ht'.1
    subst ht0
    rcases h3 with h3 | h3 <;> exact absurd h3 (lt_irrefl _)

theorem fc_tie {β t t' : ℝ} : ¬ Dom 1 (y β 0 t') 1 (y β 0 t) := by
  rintro ⟨-, -, h | h⟩ <;> simp [y] at h

theorem noFC_survives_gt {β D t : ℝ} (hβ : 0 ≤ β) (hD : 1 < D) : SurvivesN β D t ↔ t ∈ Icc 0 (e β D) := by
  have hD0 : 0 < D := by linarith
  have he1 := e_lt_one hβ hD0
  have he0 := e_nonneg (β := β) (D := D)
  constructor
  · rintro ⟨ht, hs⟩
    refine ⟨ht.1, ?_⟩
    by_contra hte
    push Not at hte
    refine hs (e β D) ⟨he0, he1.le⟩ ⟨?_, ?_, Or.inr ?_⟩
    · rw [max_at_e hD0, max_eq_right (y_ge_x hD0 hte.le)]
      unfold y; nlinarith [mul_lt_mul_of_pos_left hte hD0]
    · unfold xN y; nlinarith [mul_pos (show 0 < D - 1 by linarith) (show 0 < t - e β D by linarith)]
    · unfold xN y; nlinarith [mul_pos (show 0 < D - 1 by linarith) (show 0 < t - e β D by linarith)]
  · rintro ⟨ht0, hte⟩
    refine ⟨⟨ht0, hte.trans he1.le⟩, fun t' ht' ⟨h1, h2, h3⟩ => ?_⟩
    unfold xN y at h2
    have htt : t' ≤ t := by nlinarith
    rcases eq_or_lt_of_le htt with heq | hlt
    · subst heq
      rcases h3 with h3 | h3 <;> linarith
    · have htp : 0 < t := lt_of_le_of_lt ht'.1 hlt
      have hxy := x_ge_y hD0 htp hte
      rw [max_eq_left hxy] at h1
      have : xN t < xN t' := by unfold xN; linarith
      linarith [le_max_left (xN t') (y β D t')]

theorem noFC_survives_eq {β t : ℝ} (hβ : 0 ≤ β) : SurvivesN β 1 t ↔ t = e β 1 := by
  have hD0 : (0 : ℝ) < 1 := one_pos
  have he1 := e_lt_one hβ hD0
  have he0 := e_nonneg (β := β) (D := 1)

  have key : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ e β 1 →
      max (xN (e β 1)) (y β 1 (e β 1)) < max (xN s) (y β 1 s) := by
    intro s hs hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < e β 1 := lt_of_le_of_lt hs.1 hlt
      rw [max_at_e hD0, ← x_eq_y_at_e hD0 hpos]
      have : xN (e β 1) < xN s := by unfold xN; linarith
      linarith [le_max_left (xN s) (y β 1 s)]
    · rw [max_at_e hD0, max_eq_right (y_ge_x hD0 hgt.le)]
      unfold y; linarith
  constructor
  · rintro ⟨ht, hs⟩
    by_contra hne
    exact hs (e β 1) ⟨he0, he1.le⟩ ⟨(key t ht hne).le, by unfold xN y; linarith, Or.inl (key t ht hne)⟩
  · rintro rfl
    refine ⟨⟨he0, he1.le⟩, fun t' ht' ⟨h1, h2, h3⟩ => ?_⟩
    by_cases hne : t' = e β 1
    · subst hne
      rcases h3 with h3 | h3 <;> linarith
    · have := key t' ht' hne
      linarith

theorem noFC_survives_between {β D t : ℝ} (hβ : 0 ≤ β) (hD : 0 < D) (hD1 : D < 1) :
    SurvivesN β D t ↔ t ∈ Icc (e β D) 1 := by
  have he1 := e_lt_one hβ hD
  have he0 := e_nonneg (β := β) (D := D)
  constructor
  · rintro ⟨ht, hs⟩
    refine ⟨?_, ht.2⟩
    by_contra hte
    push Not at hte
    have hpos : 0 < e β D := lt_of_le_of_lt ht.1 hte
    refine hs (e β D) ⟨he0, he1.le⟩ ⟨?_, ?_, Or.inr ?_⟩
    · rw [max_at_e hD, ← x_eq_y_at_e hD hpos]
      have : xN (e β D) < xN t := by unfold xN; linarith
      linarith [le_max_left (xN t) (y β D t)]
    · unfold xN y; nlinarith [mul_pos (show 0 < 1 - D by linarith) (show 0 < e β D - t by linarith)]
    · unfold xN y; nlinarith [mul_pos (show 0 < 1 - D by linarith) (show 0 < e β D - t by linarith)]
  · rintro ⟨hte, ht1⟩
    refine ⟨⟨he0.trans hte, ht1⟩, fun t' ht' ⟨h1, h2, h3⟩ => ?_⟩
    unfold xN y at h2
    have htt : t ≤ t' := by nlinarith
    rcases eq_or_lt_of_le htt with heq | hlt
    · subst heq
      rcases h3 with h3 | h3 <;> linarith
    · rw [max_eq_right (y_ge_x hD hte)] at h1
      have : y β D t < y β D t' := by unfold y; nlinarith [mul_lt_mul_of_pos_left hlt hD]
      linarith [le_max_right (xN t') (y β D t')]

theorem noFC_survives_le {β D t : ℝ} (hD : D ≤ 0) : SurvivesN β D t ↔ t = 1 := by
  constructor
  · rintro ⟨ht, hs⟩
    by_contra h1
    have hlt : t < 1 := lt_of_le_of_ne ht.2 h1
    have h1t : 0 < 1 - t := by linarith
    refine hs 1 ⟨zero_le_one, le_rfl⟩ ⟨max_le ?_ ?_, ?_, Or.inr ?_⟩
    · have : xN 1 ≤ xN t := by unfold xN; linarith
      exact this.trans (le_max_left _ _)
    · have : y β D 1 ≤ y β D t := by
        unfold y; nlinarith [mul_nonneg (show 0 ≤ -D by linarith) h1t.le]
      exact this.trans (le_max_right _ _)
    · unfold xN y; nlinarith [mul_pos (show 0 < 1 - D by linarith) h1t]
    · unfold xN y; nlinarith [mul_pos (show 0 < 1 - D by linarith) h1t]
  · rintro rfl
    refine ⟨⟨zero_le_one, le_rfl⟩, fun t' ht' ⟨_, h2, h3⟩ => ?_⟩
    unfold xN y at h2
    have : 1 ≤ t' := by nlinarith
    have h1 : t' = 1 := le_antisymm ht'.2 this
    subst h1
    rcases h3 with h3 | h3 <;> linarith

theorem noFC_doer_only_iff {β D : ℝ} (hβ : 0 ≤ β) :
    (∀ t, SurvivesN β D t ↔ t = 0) ↔ 1 ≤ D ∧ 1 ≤ β := by
  have e_zero_iff : ∀ {D : ℝ}, 0 < D → (e β D = 0 ↔ 1 ≤ β) := by
    intro D hD
    unfold e
    constructor
    · intro h
      by_contra hb
      push Not at hb
      have : 0 < (1 - β) / (1 + D) := div_pos (by linarith) (by linarith)
      have := le_max_right 0 ((1 - β) / (1 + D))
      linarith
    · intro hb
      exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  constructor
  · intro h
    rcases lt_or_ge 1 D with hD | hD
    ·
      have he := (noFC_survives_gt hβ hD (t := e β D)).2 ⟨e_nonneg, le_rfl⟩
      exact ⟨hD.le, (e_zero_iff (by linarith)).1 ((h _).1 he)⟩
    · rcases eq_or_lt_of_le hD with hD1 | hD1
      · subst hD1
        have he := (noFC_survives_eq hβ (t := e β 1)).2 rfl
        exact ⟨le_rfl, (e_zero_iff one_pos).1 ((h _).1 he)⟩
      · exfalso
        rcases lt_or_ge 0 D with hD0 | hD0
        · have := (h 1).1 ((noFC_survives_between hβ hD0 hD1).2 ⟨(e_lt_one hβ hD0).le, le_rfl⟩)
          norm_num at this
        · have := (h 1).1 ((noFC_survives_le hD0).2 rfl)
          norm_num at this
  · rintro ⟨hD, hb⟩ t
    have he : e β D = 0 := (e_zero_iff (by linarith)).2 hb
    rcases eq_or_lt_of_le hD with hD1 | hD1
    · subst hD1
      rw [noFC_survives_eq hβ, he]
    · rw [noFC_survives_gt hβ hD1, he]
      constructor
      · rintro ⟨h0, h1⟩; exact le_antisymm h1 h0
      · rintro rfl; exact ⟨le_rfl, le_rfl⟩

theorem decisive_example :
    (1 : ℝ) / (2 / 3) - 1 / 2 = 1 ∧ (2 / 3 : ℝ) * (1 + 1 / 2) = 1 ∧
    Dom (xN (1 / 4)) (y (1 / 2) 1 (1 / 4)) (xN 0) (y (1 / 2) 1 0) ∧
    xN (1 / 4) = 3 / 4 ∧ y (1 / 2) 1 (1 / 4) = 3 / 4 ∧
    ∀ t, SurvivesN (1 / 2) 1 t ↔ t = 1 / 4 := by
  have he : e (1 / 2) 1 = 1 / 4 := by unfold e; norm_num [max_def]
  refine ⟨by norm_num, by norm_num, ?_, by unfold xN; norm_num, by unfold y; norm_num, fun t => ?_⟩
  · unfold Dom xN y; norm_num [max_def]
  · rw [noFC_survives_eq (by norm_num), he]

theorem half_zero_example : ∀ t, SurvivesN 0 2 t ↔ t ∈ Icc 0 (1 / 3) := by
  intro t
  have he : e 0 2 = 1 / 3 := by unfold e; norm_num [max_def]
  rw [noFC_survives_gt le_rfl (by norm_num), he]

end Lex.CopyShares
