import Lex.CopyShares

namespace Lex.CopyLevels

open Set CopyShares

def Better (a' b' a b : ℝ) : Prop := (∀ φ : ℝ → ℝ, Chooser φ → φ a + φ b ≤ φ a' + φ b') ∧ ∃ φ : ℝ → ℝ, Chooser φ ∧ φ a + φ b < φ a' + φ b'

theorem dom_levels_iff {s o β D t t' : ℝ} :
    Better (s - xN t') (o - y β D t') (s - xN t) (o - y β D t) ↔ Dom (xN t') (y (β + (s - o)) D t') (xN t) (y (β + (s - o)) D t) := by
  rw [dom_iff_choosers]
  have key : ∀ (ψ : ℝ → ℝ) (c : ℝ), Chooser ψ → Chooser fun x => ψ (x + c) := fun ψ c h =>
    ⟨fun x y hxy => h.1 (by linarith), by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have := h.2.2 (mem_univ (x + c)) (mem_univ (y + c)) ha hb hab
      simp only [smul_eq_mul] at this ⊢
      rwa [show a * (x + c) + b * (y + c) = a * x + b * y + (a + b) * c by ring, hab, one_mul] at this⟩
  have e1 : ∀ t, s - xN t = -xN t + s := fun t => by ring
  have e2 : ∀ t, o - y β D t = -y (β + (s - o)) D t + s := fun t => by unfold y; ring
  have e1' : ∀ t, -xN t = s - xN t + -s := fun t => by ring
  have e2' : ∀ t, -y (β + (s - o)) D t = o - y β D t + -s := fun t => by unfold y; ring
  constructor
  · rintro ⟨h, φ, hφ, hs⟩
    refine ⟨fun ψ hψ => ?_, fun x => φ (x + s), key φ s hφ, ?_⟩
    · have := h _ (key ψ (-s) hψ)
      simpa only [← e1', ← e2'] using this
    · simpa only [e1, e2] using hs
  · rintro ⟨h, φ, hφ, hs⟩
    refine ⟨fun ψ hψ => ?_, fun x => φ (x + -s), key φ (-s) hφ, ?_⟩
    · have := h _ (key ψ s hψ)
      simpa only [e1, e2] using this
    · simpa only [← e1', ← e2'] using hs

def Survives (s o β D t : ℝ) : Prop := t ∈ Icc (0 : ℝ) 1 ∧ ∀ t' ∈ Icc (0 : ℝ) 1, ¬ Better (s - xN t') (o - y β D t') (s - xN t) (o - y β D t)

theorem survives_iff {s o β D t : ℝ} : Survives s o β D t ↔ SurvivesN (β + (s - o)) D t :=
  and_congr_right fun _ => forall₂_congr fun _ _ => not_congr dom_levels_iff

noncomputable def meet (b D : ℝ) : ℝ := min 1 (max 0 ((1 - b) / (1 + D)))

variable {b D t : ℝ}

theorem meet_mem : meet b D ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem y_le_x (hD : 0 < D) (h : t ≤ meet b D) (h0 : 0 < meet b D) : y b D t ≤ xN t := by
  have h1 : t ≤ max 0 ((1 - b) / (1 + D)) := h.trans (min_le_right _ _)
  have h2 : 0 < max 0 ((1 - b) / (1 + D)) := lt_of_lt_of_le h0 (min_le_right _ _)
  have h3 : 0 < (1 - b) / (1 + D) := by by_contra hc; rw [max_eq_left (not_lt.1 hc)] at h2; exact lt_irrefl _ h2
  rw [max_eq_right h3.le, le_div_iff₀ (by linarith)] at h1
  unfold y xN; nlinarith

theorem x_le_y (hD : 0 < D) (h : meet b D ≤ t) (h1 : meet b D < 1) : xN t ≤ y b D t := by
  have h2 : max 0 ((1 - b) / (1 + D)) ≤ t := by
    rcases min_cases (1 : ℝ) (max 0 ((1 - b) / (1 + D))) with ⟨e, _⟩ | ⟨e, _⟩
    · unfold meet at h1; rw [e] at h1; exact absurd h1 (lt_irrefl _)
    · unfold meet at h; rwa [e] at h
  have h3 := (le_max_right _ _).trans h2
  rw [div_le_iff₀ (by linarith)] at h3
  unfold y xN; nlinarith

theorem max_below (hD : 0 < D) {t t' : ℝ} (htt : t < t') (h : t' ≤ meet b D) (h0 : 0 ≤ t) : max (xN t') (y b D t') < max (xN t) (y b D t) := by
  have h' : 0 < meet b D := by linarith
  rw [max_eq_left (y_le_x hD h h'), max_eq_left (y_le_x hD (htt.le.trans h) h')]
  unfold xN; linarith

theorem max_above (hD : 0 < D) {t t' : ℝ} (htt : t' < t) (h : meet b D ≤ t') (h1 : t ≤ 1) : max (xN t') (y b D t') < max (xN t) (y b D t) := by
  have h' : meet b D < 1 := by linarith
  rw [max_eq_right (x_le_y hD h h'), max_eq_right (x_le_y hD (h.trans htt.le) h')]
  unfold y; nlinarith

theorem sum_sub (t t' : ℝ) : xN t' + y b D t' = xN t + y b D t + (D - 1) * (t' - t) := by unfold xN y; ring

theorem survivesN_gt (hD : 1 < D) : SurvivesN b D t ↔ t ∈ Icc 0 (meet b D) := by
  have hD0 : 0 < D := by linarith
  constructor
  · rintro ⟨⟨h0, h1⟩, h⟩
    refine ⟨h0, not_lt.1 fun hlt => h (meet b D) meet_mem ?_⟩
    have hm := max_above hD0 hlt le_rfl h1
    exact ⟨hm.le, by rw [sum_sub t]; nlinarith, Or.inl hm⟩
  · rintro ⟨h0, h⟩
    refine ⟨⟨h0, h.trans meet_mem.2⟩, fun t' ht' ⟨d1, d2, d3⟩ => ?_⟩
    rw [sum_sub t] at d2 d3
    have h2 : t' ≤ t := by nlinarith
    rcases h2.eq_or_lt with rfl | hlt
    · rcases d3 with h3 | h3 <;> linarith
    · exact absurd d1 (not_le.2 (max_below hD0 hlt h ht'.1))

theorem survivesN_eq : SurvivesN b 1 t ↔ t = meet b 1 := by
  constructor
  · rintro ⟨⟨h0, h1⟩, h⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm := max_below one_pos hlt le_rfl h0
      exact h _ meet_mem ⟨hm.le, by rw [sum_sub t]; linarith, Or.inl hm⟩
    · have hm := max_above one_pos hlt le_rfl h1
      exact h _ meet_mem ⟨hm.le, by rw [sum_sub t]; linarith, Or.inl hm⟩
  · rintro rfl
    refine ⟨meet_mem, fun t' ht' ⟨d1, d2, d3⟩ => ?_⟩
    rw [sum_sub (meet b 1)] at d3
    rcases lt_trichotomy t' (meet b 1) with hlt | rfl | hlt
    · exact absurd d1 (not_le.2 (max_below one_pos hlt le_rfl ht'.1))
    · rcases d3 with h3 | h3 <;> linarith
    · exact absurd d1 (not_le.2 (max_above one_pos hlt le_rfl ht'.2))

theorem survivesN_between (hD0 : 0 < D) (hD : D < 1) : SurvivesN b D t ↔ t ∈ Icc (meet b D) 1 := by
  constructor
  · rintro ⟨⟨h0, h1⟩, h⟩
    refine ⟨not_lt.1 fun hlt => h (meet b D) meet_mem ?_, h1⟩
    have hm := max_below hD0 hlt le_rfl h0
    exact ⟨hm.le, by rw [sum_sub t]; nlinarith, Or.inl hm⟩
  · rintro ⟨h, h1⟩
    refine ⟨⟨meet_mem.1.trans h, h1⟩, fun t' ht' ⟨d1, d2, d3⟩ => ?_⟩
    rw [sum_sub t] at d2 d3
    have h2 : t ≤ t' := by nlinarith
    rcases h2.eq_or_lt with rfl | hlt
    · rcases d3 with h3 | h3 <;> linarith
    · exact absurd d1 (not_le.2 (max_above hD0 hlt h ht'.2))

variable {s o β : ℝ}

theorem survives_gt (hD : 1 < D) : Survives s o β D t ↔ t ∈ Icc 0 (meet (β + (s - o)) D) := survives_iff.trans (survivesN_gt hD)
theorem survives_eq : Survives s o β 1 t ↔ t = meet (β + (s - o)) 1 := survives_iff.trans survivesN_eq
theorem survives_between (hD0 : 0 < D) (hD : D < 1) : Survives s o β D t ↔ t ∈ Icc (meet (β + (s - o)) D) 1 := survives_iff.trans (survivesN_between hD0 hD)
theorem survives_le (hD : D ≤ 0) : Survives s o β D t ↔ t = 1 := survives_iff.trans (noFC_survives_le hD)

theorem meet_eq_zero_iff (hD : 0 < 1 + D) : meet b D = 0 ↔ 1 ≤ b := by
  unfold meet
  constructor
  · intro h
    by_contra hb
    have h1 : 0 < (1 - b) / (1 + D) := div_pos (by linarith [not_le.1 hb]) hD
    have : 0 < min 1 (max 0 ((1 - b) / (1 + D))) := lt_min one_pos (lt_of_lt_of_le h1 (le_max_right _ _))
    linarith
  · intro h
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le), min_eq_right zero_le_one]

theorem doer_only_iff : (∀ t, Survives s o β D t ↔ t = 0) ↔ 1 ≤ D ∧ o - β ≤ s - 1 := by
  constructor
  · intro h
    rcases lt_trichotomy D 1 with hD | rfl | hD
    · exfalso
      rcases le_or_gt D 0 with h0 | h0
      · have := (h 1).1 ((survives_le h0).2 rfl); norm_num at this
      · have := (h 1).1 ((survives_between h0 hD).2 ⟨meet_mem.2, le_rfl⟩); norm_num at this
    · have := (h _).1 (survives_eq.2 rfl)
      rw [meet_eq_zero_iff (by norm_num)] at this
      exact ⟨le_rfl, by linarith⟩
    · have := (h _).1 ((survives_gt hD).2 ⟨meet_mem.1, le_rfl⟩)
      rw [meet_eq_zero_iff (by linarith)] at this
      exact ⟨hD.le, by linarith⟩
  · rintro ⟨hD, h⟩ t
    have hm : meet (β + (s - o)) D = 0 := (meet_eq_zero_iff (by linarith)).2 (by linarith)
    rcases hD.eq_or_lt with rfl | hD
    · rw [survives_eq, hm]
    · rw [survives_gt hD, hm, Icc_self, mem_singleton_iff]

theorem doer_higher : (1 : ℝ) / (2 / 3) - 1 / 2 = 1 ∧ (∀ o t : ℝ, Survives o o (1 / 2) 1 t ↔ t = 1 / 4) ∧ ∀ o t : ℝ, Survives (o + 2) o (1 / 2) 1 t ↔ t = 0 := by
  refine ⟨by norm_num, fun o t => ?_, fun o => doer_only_iff.2 ⟨le_rfl, by linarith⟩⟩
  rw [survives_eq, show meet (1 / 2 + (o - o)) 1 = 1 / 4 by unfold meet; rw [sub_self]; norm_num]

end Lex.CopyLevels
