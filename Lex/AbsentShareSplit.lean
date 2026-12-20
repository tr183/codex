import Lex.Admission

namespace Lex.AbsentShareSplit

open Lex

structure Row where
  a : ℝ
  f : ℝ
  u : ℝ
  v : ℝ

def at_ (r : Row) (x : ℝ) : ℝ × ℝ := (r.a - r.u * x, r.f - r.v * (1 - x))

def pv (p : ℝ × ℝ) (φ : ℝ → ℝ) : ℝ := φ p.1 + φ p.2

def val {Θ : Type*} (R : Θ → Row) (x : ℝ) : Θ → (ℝ → ℝ) → ℝ := fun θ φ => pv (at_ (R θ) x) φ

theorem strict_of_rise {p q : ℝ × ℝ}
    (h : min p.1 p.2 < min q.1 q.2 ∨ p.1 + p.2 < q.1 + q.2) : ∃ φ, Chooser φ ∧ pv p φ < pv q φ := by
  rcases h with h | h
  · refine ⟨fun t => min t (min q.1 q.2), chooser_min _, ?_⟩
    unfold pv
    show min p.1 (min q.1 q.2) + min p.2 (min q.1 q.2) < min q.1 (min q.1 q.2) + min q.2 (min q.1 q.2)
    have hq1 : min q.1 q.2 ≤ q.1 := min_le_left _ _
    have hq2 : min q.1 q.2 ≤ q.2 := min_le_right _ _
    rw [min_eq_right hq1, min_eq_right hq2]
    rcases le_total p.1 p.2 with h12 | h12
    · rw [min_eq_left h12] at h
      have : min p.1 (min q.1 q.2) = p.1 := min_eq_left h.le
      rw [this]
      linarith [min_le_right p.2 (min q.1 q.2)]
    · rw [min_eq_right h12] at h
      have : min p.2 (min q.1 q.2) = p.2 := min_eq_left h.le
      rw [this]
      linarith [min_le_right p.1 (min q.1 q.2)]
  · exact ⟨id, chooser_id, by unfold pv; simpa using h⟩

theorem beats_of_rows {Θ : Type*} {A : Set Θ} {P Q : Θ → ℝ × ℝ}
    (hw : ∀ θ ∈ A, min (P θ).1 (P θ).2 ≤ min (Q θ).1 (Q θ).2 ∧ (P θ).1 + (P θ).2 ≤ (Q θ).1 + (Q θ).2)
    (hs : ∃ θ ∈ A, min (P θ).1 (P θ).2 < min (Q θ).1 (Q θ).2 ∨ (P θ).1 + (P θ).2 < (Q θ).1 + (Q θ).2) :
    Admission.Beats A (fun θ φ => pv (Q θ) φ) (fun θ φ => pv (P θ) φ) := by
  refine ⟨fun θ hθ φ hφ => General.Thresholds.pair_le hφ (hw θ hθ).1 (hw θ hθ).2, ?_⟩
  obtain ⟨θ, hθ, h⟩ := hs
  obtain ⟨φ, hφ, hlt⟩ := strict_of_rise h
  exact ⟨θ, hθ, φ, hφ, hlt⟩

theorem not_beats_of_sum_lt {Θ : Type*} {A : Set Θ} {P Q : Θ → ℝ × ℝ}
    (h : ∃ θ ∈ A, (Q θ).1 + (Q θ).2 < (P θ).1 + (P θ).2) :
    ¬ Admission.Beats A (fun θ φ => pv (Q θ) φ) (fun θ φ => pv (P θ) φ) := by
  apply Admission.not_beats_of_reverse
  obtain ⟨θ, hθ, hlt⟩ := h
  exact ⟨θ, hθ, id, chooser_id, by unfold pv; simpa using hlt⟩

variable {Θ : Type*} {A : Set Θ} {R : Θ → Row} {x : ℝ}

theorem at_zero (r : Row) : at_ r 0 = (r.a, r.f - r.v) := by simp [at_]

theorem at_one (r : Row) : at_ r 1 = (r.a - r.u, r.f) := by simp [at_]

theorem share_beats_several (hx : 0 < x) (hu : ∀ θ ∈ A, 0 ≤ (R θ).u) (hv : ∀ θ ∈ A, 0 ≤ (R θ).v)
    (hc : ∀ θ ∈ A, (R θ).u ≤ (R θ).v) (hl : ∀ θ ∈ A, (R θ).f - (R θ).v ≤ (R θ).a - (R θ).u * x)
    (hs : ∃ θ ∈ A, (R θ).u < (R θ).v ∨ (0 < (R θ).v ∧ (R θ).f - (R θ).v < (R θ).a - (R θ).u * x)) :
    Admission.Beats A (val R x) (val R 0) := by
  have key : ∀ θ ∈ A, min (at_ (R θ) 0).1 (at_ (R θ) 0).2 = (R θ).f - (R θ).v := fun θ hθ => by
    rw [at_zero]
    exact min_eq_right (by nlinarith [hu θ hθ, hl θ hθ])
  refine beats_of_rows (P := fun θ => at_ (R θ) 0) (Q := fun θ => at_ (R θ) x) (fun θ hθ => ⟨?_, ?_⟩) ?_
  · rw [key θ hθ]
    simp only [at_]
    exact le_min (hl θ hθ) (by nlinarith [hv θ hθ])
  · simp only [at_]
    nlinarith [hc θ hθ]
  · obtain ⟨θ, hθ, h⟩ := hs
    refine ⟨θ, hθ, ?_⟩
    rcases h with h | ⟨h0, h1⟩
    · right
      simp only [at_]
      nlinarith
    · left
      rw [key θ hθ]
      simp only [at_]
      exact lt_min h1 (by nlinarith)

theorem share_beats_joint (hx : x < 1) (hu : ∀ θ ∈ A, 0 ≤ (R θ).u) (hv : ∀ θ ∈ A, 0 ≤ (R θ).v)
    (hc : ∀ θ ∈ A, (R θ).v ≤ (R θ).u) (hl : ∀ θ ∈ A, (R θ).a - (R θ).u ≤ (R θ).f - (R θ).v * (1 - x))
    (hs : ∃ θ ∈ A, (R θ).v < (R θ).u ∨ (0 < (R θ).u ∧ (R θ).a - (R θ).u < (R θ).f - (R θ).v * (1 - x))) :
    Admission.Beats A (val R x) (val R 1) := by
  have key : ∀ θ ∈ A, min (at_ (R θ) 1).1 (at_ (R θ) 1).2 = (R θ).a - (R θ).u := fun θ hθ => by
    rw [at_one]
    exact min_eq_left (by nlinarith [hv θ hθ, hl θ hθ])
  refine beats_of_rows (P := fun θ => at_ (R θ) 1) (Q := fun θ => at_ (R θ) x) (fun θ hθ => ⟨?_, ?_⟩) ?_
  · rw [key θ hθ]
    simp only [at_]
    exact le_min (by nlinarith [hu θ hθ]) (hl θ hθ)
  · simp only [at_]
    nlinarith [hc θ hθ]
  · obtain ⟨θ, hθ, h⟩ := hs
    refine ⟨θ, hθ, ?_⟩
    rcases h with h | ⟨h0, h1⟩
    · right
      simp only [at_]
      nlinarith
    · left
      rw [key θ hθ]
      simp only [at_]
      exact lt_min (by nlinarith) h1

theorem not_beats_both_of_ne (hx0 : 0 < x) (hx1 : x < 1) (h : ∃ θ ∈ A, (R θ).u ≠ (R θ).v) :
    ¬ (Admission.Beats A (val R x) (val R 0) ∧ Admission.Beats A (val R x) (val R 1)) := by
  rintro ⟨h0, h1⟩
  obtain ⟨θ, hθ, hne⟩ := h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine not_beats_of_sum_lt (P := fun θ => at_ (R θ) 1) (Q := fun θ => at_ (R θ) x) ⟨θ, hθ, ?_⟩ h1
    simp only [at_]
    nlinarith
  · refine not_beats_of_sum_lt (P := fun θ => at_ (R θ) 0) (Q := fun θ => at_ (R θ) x) ⟨θ, hθ, ?_⟩ h0
    simp only [at_]
    nlinarith

theorem equal_cost_beats_both (hA : A.Nonempty) (hx0 : 0 < x) (hx1 : x < 1)
    (he : ∀ θ ∈ A, (R θ).u = (R θ).v) (hp : ∀ θ ∈ A, 0 < (R θ).v)
    (h1 : ∀ θ ∈ A, (R θ).a - (R θ).f < (R θ).v * x) (h2 : ∀ θ ∈ A, (R θ).f - (R θ).a < (R θ).v * (1 - x)) :
    Admission.Beats A (val R x) (val R 0) ∧ Admission.Beats A (val R x) (val R 1) := by
  obtain ⟨θ₀, hθ₀⟩ := hA
  refine ⟨share_beats_several hx0 (fun θ hθ => (he θ hθ).symm ▸ (hp θ hθ).le) (fun θ hθ => (hp θ hθ).le)
      (fun θ hθ => (he θ hθ).le) (fun θ hθ => ?_) ⟨θ₀, hθ₀, Or.inr ⟨hp θ₀ hθ₀, ?_⟩⟩,
    share_beats_joint hx1 (fun θ hθ => (he θ hθ).symm ▸ (hp θ hθ).le) (fun θ hθ => (hp θ hθ).le)
      (fun θ hθ => (he θ hθ).symm.le) (fun θ hθ => ?_) ⟨θ₀, hθ₀, Or.inr ⟨(he θ₀ hθ₀).symm ▸ hp θ₀ hθ₀, ?_⟩⟩⟩
  · rw [he θ hθ]; nlinarith [h2 θ hθ]
  · rw [he θ₀ hθ₀]; nlinarith [h2 θ₀ hθ₀]
  · rw [he θ hθ]; nlinarith [h1 θ hθ]
  · rw [he θ₀ hθ₀]; nlinarith [h1 θ₀ hθ₀]

theorem equalizing_level (a f c : ℝ) (hc : 0 < c) :
    at_ ⟨a, f, c, c⟩ ((a - f + c) / (2 * c)) = ((a + f - c) / 2, (a + f - c) / 2) := by
  simp only [at_, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

theorem equalizing_above_several {a f c : ℝ} (h : f - c < a) : min a (f - c) < (a + f - c) / 2 := by
  rcases le_total a (f - c) with h' | h'
  · linarith
  · rw [min_eq_right h']; linarith

theorem equalizing_above_joint {a f c : ℝ} (h : a - c < f) : min (a - c) f < (a + f - c) / 2 := by
  rcases le_total (a - c) f with h' | h'
  · rw [min_eq_left h']; linarith
  · linarith

theorem lower_le_equalizing (a f c x : ℝ) :
    min (at_ ⟨a, f, c, c⟩ x).1 (at_ ⟨a, f, c, c⟩ x).2 ≤ (a + f - c) / 2 := by
  simp only [at_]
  have := min_le_left (a - c * x) (f - c * (1 - x))
  have := min_le_right (a - c * x) (f - c * (1 - x))
  linarith

def lot {Θ : Type*} (R : Θ → Row) (p : ℝ) : Θ → (ℝ → ℝ) → ℝ :=
  fun θ φ => p * pv (at_ (R θ) 1) φ + (1 - p) * pv (at_ (R θ) 0) φ

theorem share_beats_lot {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hs : ∃ θ ∈ A, 0 < (R θ).u) : Admission.Beats A (val R p) (lot R p) := by
  constructor
  · intro θ _ φ hφ
    simp only [lot, val, pv, at_]
    have j1 := Chooser.jensen2 hφ (a := (R θ).a - (R θ).u) (b := (R θ).a) hp0.le hp1.le
    have j2 := Chooser.jensen2 hφ (a := (R θ).f) (b := (R θ).f - (R θ).v) hp0.le hp1.le
    have e1 : p * ((R θ).a - (R θ).u) + (1 - p) * (R θ).a = (R θ).a - (R θ).u * p := by ring
    have e2 : p * (R θ).f + (1 - p) * ((R θ).f - (R θ).v) = (R θ).f - (R θ).v * (1 - p) := by ring
    rw [e1] at j1
    rw [e2] at j2
    simp only [sub_zero, mul_one, mul_zero, sub_self] at *
    nlinarith
  · obtain ⟨θ, hθ, hu0⟩ := hs
    set c := (R θ).a - (R θ).u * p
    refine ⟨θ, hθ, fun t => min t c, chooser_min c, ?_⟩
    have j2 := Chooser.jensen2 (chooser_min c) (a := (R θ).f) (b := (R θ).f - (R θ).v) hp0.le hp1.le
    have e2 : p * (R θ).f + (1 - p) * ((R θ).f - (R θ).v) = (R θ).f - (R θ).v * (1 - p) := by ring
    rw [e2] at j2
    simp only [lot, val, pv, at_, sub_zero, mul_one, mul_zero, sub_self]
    have m1 : min ((R θ).a - (R θ).u) c = (R θ).a - (R θ).u := min_eq_left (by simp only [c]; nlinarith)
    have m2 : min (R θ).a c = c := min_eq_right (by simp only [c]; nlinarith)
    have m3 : min c c = c := min_self c
    rw [m1, m2, m3]
    have gap : p * ((R θ).a - (R θ).u) + (1 - p) * c < c := by
      simp only [c]; nlinarith [mul_pos hu0 (mul_pos hp0 (by linarith : (0 : ℝ) < 1 - p))]
    nlinarith

def exampleRow : Row := ⟨10, 10, 4, 4⟩

theorem example_beats_both :
    Admission.Beats (Set.univ : Set Unit) (val (fun _ => exampleRow) (1 / 2)) (val (fun _ => exampleRow) 0) ∧
      Admission.Beats (Set.univ : Set Unit) (val (fun _ => exampleRow) (1 / 2)) (val (fun _ => exampleRow) 1) :=
  equal_cost_beats_both ⟨(), trivial⟩ (by norm_num) (by norm_num) (fun _ _ => rfl)
    (fun _ _ => by norm_num [exampleRow]) (fun _ _ => by norm_num [exampleRow]) (fun _ _ => by norm_num [exampleRow])

theorem example_levels :
    at_ exampleRow 0 = (10, 6) ∧ at_ exampleRow 1 = (6, 10) ∧ at_ exampleRow (1 / 2) = (8, 8) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [at_, exampleRow, Prod.mk.injEq] <;> norm_num

theorem floor_example :
    Admission.Beats (Set.univ : Set Unit) (val (fun _ => (⟨12, 15, 5, 6⟩ : Row)) (3 / 10))
        (val (fun _ => (⟨12, 15, 5, 6⟩ : Row)) 0) ∧
      at_ ⟨12, 15, 5, 6⟩ (3 / 11) = (117 / 11, 117 / 11) ∧
      min (at_ ⟨12, 15, 5, 6⟩ 1).1 (at_ ⟨12, 15, 5, 6⟩ 1).2 = 7 ∧
      min (at_ ⟨12, 15, 5, 6⟩ 0).1 (at_ ⟨12, 15, 5, 6⟩ 0).2 = 9 := by
  refine ⟨share_beats_several (by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
      (fun _ _ => by norm_num) (fun _ _ => by norm_num) ⟨(), trivial, Or.inl (by norm_num)⟩, ?_, ?_, ?_⟩
  · simp only [at_, Prod.mk.injEq]; norm_num
  · simp only [at_]; norm_num
  · simp only [at_]; norm_num

end Lex.AbsentShareSplit
