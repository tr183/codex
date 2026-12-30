import Lex.OneGainsOneLoses

namespace Lex.SameChances

open Finset Contract OneGainsOneLoses

variable {Ω : Type*} {Z : Finset Ω} {p f g : Ω → ℝ} {w₁ w₂ y z u v : ℝ}

noncomputable def value (Z : Finset Ω) (p f g : Ω → ℝ) (w₁ w₂ E : ℝ) (φ : ℝ → ℝ) (y : ℝ) : ℝ := ∑ s ∈ Z, p s * (w₁ * φ (f s + y) + w₂ * φ (g s + (E - y)))

def Superior (Z : Finset Ω) (p f g : Ω → ℝ) (w₁ w₂ E z y : ℝ) : Prop :=
  (∀ φ, Chooser φ → value Z p f g w₁ w₂ E φ y ≤ value Z p f g w₁ w₂ E φ z) ∧ ∃ φ, Chooser φ ∧ value Z p f g w₁ w₂ E φ y < value Z p f g w₁ w₂ E φ z

def Alike (Z : Finset Ω) (p f g : Ω → ℝ) : Prop := ∀ ψ : ℝ → ℝ, ∑ s ∈ Z, p s * ψ (g s) = ∑ s ∈ Z, p s * ψ (f s)

theorem value_alike (h : Alike Z p f g) (φ : ℝ → ℝ) (E y : ℝ) : value Z p f g w₁ w₂ E φ y = ∑ s ∈ Z, p s * (w₁ * φ (f s + y) + w₂ * φ (f s + (E - y))) := by
  have := h fun x => w₂ * φ (x + (E - y))
  simp only [value, mul_add, sum_add_distrib] at this ⊢
  rw [this]

theorem left_iff (hZ : Z.Nonempty) (hp : ∀ s ∈ Z, 0 < p s) (h : Alike Z p f g) (h2 : 0 < w₂) (h1 : w₂ < w₁) (hy : y ∈ Set.Icc u v) :
    (¬ ∃ z ∈ Set.Icc u v, Superior Z p f g w₁ w₂ (u + v) z y) ↔ (u + v) / 2 ≤ y := by
  have h10 : 0 < w₁ := h2.trans h1
  constructor
  · intro hno
    by_contra hc
    rw [not_le] at hc
    have hδ : 0 < (u + v) / 2 - y := sub_pos.2 hc
    have key : ∀ (φ : ℝ → ℝ), Chooser φ → ∀ s ∈ Z, w₁ * φ (f s + y) + w₂ * φ (f s + (u + v - y)) ≤ w₁ * φ (f s + (u + v) / 2) + w₂ * φ (f s + (u + v - (u + v) / 2)) := fun φ hφ s _ => by
      have := (trade_weak_iff (m := w₁) (n := w₂) (a := f s + y) (g := (u + v) / 2 - y) (b := f s + (u + v) / 2) (d := (u + v) / 2 - y) h10.le h2 hδ.le hδ).2
        ⟨by linarith, by rw [min_eq_left (by linarith)]; exact mul_le_mul_of_nonneg_right h1.le hδ.le⟩ φ hφ
      convert this using 3 <;> ring_nf
    refine hno ⟨(u + v) / 2, ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩, fun φ hφ => ?_, id, chooser_id, ?_⟩
    · rw [value_alike h, value_alike h]
      exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (key φ hφ s hs) (hp s hs).le
    · rw [value_alike h, value_alike h]
      refine sum_lt_sum_of_nonempty hZ fun s hs => mul_lt_mul_of_pos_left ?_ (hp s hs)
      simp only [id]
      nlinarith [mul_pos (sub_pos.2 h1) hδ]
  · rintro hge ⟨z, hz, hw, φ, hφ, hlt⟩
    rcases lt_trichotomy z y with hzy | rfl | hzy
    · have h3 := hw id chooser_id
      rw [value_alike h, value_alike h] at h3
      refine absurd h3 (not_le.2 (sum_lt_sum_of_nonempty hZ fun s hs => mul_lt_mul_of_pos_left ?_ (hp s hs)))
      simp only [id]
      nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hzy)]
    · exact lt_irrefl _ hlt
    · obtain ⟨q, hq, hmin⟩ := Z.exists_min_image f hZ
      have h3 := hw _ (chooser_min (f q + (u + v - y)))
      rw [value_alike h, value_alike h] at h3
      have top : ∀ s ∈ Z, ∀ x, y ≤ x → min (f s + x) (f q + (u + v - y)) = f q + (u + v - y) := fun s hs x hx => min_eq_right (by linarith [hmin s hs])
      refine absurd h3 (not_le.2 (sum_lt_sum (fun s hs => mul_le_mul_of_nonneg_left ?_ (hp s hs).le) ⟨q, hq, mul_lt_mul_of_pos_left ?_ (hp q hq)⟩))
      · rw [top s hs z hzy.le, top s hs y le_rfl]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (min_le_min_right _ (by linarith)) h2.le) _
      · rw [top q hq z hzy.le, top q hq y le_rfl, min_self, min_eq_left (by linarith)]
        nlinarith [mul_pos h2 (sub_pos.2 hzy)]

theorem estate_iff {E : ℝ} (hZ : Z.Nonempty) (hp : ∀ s ∈ Z, 0 < p s) (h : Alike Z p f g) (h2 : 0 < w₂) (h1 : w₂ < w₁) (hy : y ∈ Set.Icc 0 E) :
    (¬ ∃ z ∈ Set.Icc 0 E, Superior Z p f g w₁ w₂ E z y) ↔ E / 2 ≤ y := by
  have := left_iff (u := 0) (v := E) hZ hp h h2 h1 hy
  rwa [zero_add] at this

theorem debts_iff {D b : ℝ} (hZ : Z.Nonempty) (hp : ∀ s ∈ Z, 0 < p s) (h : Alike Z p f g) (h2 : 0 < w₂) (h1 : w₂ < w₁) (hb : b ∈ Set.Icc 0 D) :
    (¬ ∃ c ∈ Set.Icc 0 D, Superior Z p f g w₁ w₂ (-D) (-c) (-b)) ↔ b ≤ D / 2 := by
  have h3 := left_iff (u := -D) (v := 0) (y := -b) hZ hp h h2 h1 ⟨neg_le_neg hb.2, neg_nonpos.2 hb.1⟩
  rw [add_zero] at h3
  have e : (∃ c ∈ Set.Icc 0 D, Superior Z p f g w₁ w₂ (-D) (-c) (-b)) ↔ ∃ z ∈ Set.Icc (-D) 0, Superior Z p f g w₁ w₂ (-D) z (-b) :=
    ⟨fun ⟨c, hc, hs⟩ => ⟨-c, ⟨neg_le_neg hc.2, neg_nonpos.2 hc.1⟩, hs⟩, fun ⟨z, hz, hs⟩ => ⟨-z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, by rwa [neg_neg]⟩⟩
  rw [e, h3]
  constructor <;> intro h <;> linarith

theorem not_enough : Superior (univ : Finset (Fin 2)) (fun _ => 1 / 2) ![0, 10] ![5, 4] 1 (1 / 2) 4 3 2 := by
  have h1 : ∀ φ, Chooser φ → 1 * φ 2 + 1 / 2 * φ 7 ≤ 1 * φ 3 + 1 / 2 * φ 5 := fun φ hφ => by
    have := (trade_weak_iff (m := 1) (n := 1 / 2) (a := 2) (g := 1) (b := 5) (d := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num) φ hφ
    norm_num at this ⊢; exact this
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · have h2 := h1 φ hφ
    have h3 := hφ.1 (show (12 : ℝ) ≤ 13 by norm_num)
    simp only [value, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num at h2 h3 ⊢
    linarith
  · norm_num [value, Fin.sum_univ_two]

end Lex.SameChances
