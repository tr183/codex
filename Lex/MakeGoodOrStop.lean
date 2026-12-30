import Lex.ForceFormula

namespace Lex.MakeGoodOrStop

open Finset FiniteLots Contract ForceFormula

variable {x y g h w : ℝ}

def ends (x g h : ℝ) : ℝ := x + max (g - h) 0

theorem pair_iff (hw : 0 < w) (hg : 0 < g) (hh : 0 < h) : Weak univ ![w, w] ![ends x g h, y] ![x + g, y - h] ↔ y ≤ x + max g h := by
  unfold ends
  rcases le_total h g with hgh | hgh
  · rw [max_eq_left (sub_nonneg.2 hgh), max_eq_left hgh]
    have e : Weak univ ![w, w] ![x + (g - h), y] ![x + g, y - h] ↔ Weak univ ![w, w] ![y, x + (g - h)] ![y - h, x + g] := by
      refine forall₂_congr fun φ _ => ?_
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> intro h <;> linarith
    rw [e, trade_weak hw hw (by linarith) (by linarith)]
    constructor
    · rintro ⟨h1, -⟩; linarith
    · intro h1
      refine ⟨by linarith, mul_le_mul_of_nonneg_left ?_ hw.le⟩
      rw [min_eq_left h1]
      linarith
  · rw [max_eq_right (sub_nonpos.2 hgh), max_eq_right hgh, add_zero]
    have e : Weak univ ![w, w] ![x, y] ![x + g, y - h] ↔ Weak univ ![w, w] ![y, x] ![y - h, x + g] := by
      refine forall₂_congr fun φ _ => ?_
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> intro h <;> linarith
    rw [e, trade_weak hw hw (by linarith) (by linarith)]
    constructor
    · rintro ⟨h1, -⟩; linarith
    · intro h1
      refine ⟨by linarith, mul_le_mul_of_nonneg_left ?_ hw.le⟩
      have : y - h + g ≤ min y (x + g) := le_min (by linarith) (by linarith)
      linarith

theorem pair_of_gain (hw : 0 ≤ w) (hg : 0 ≤ g) (hh : 0 ≤ h) (hy : y ≤ x + g) : Weak univ ![w, w] ![ends x g h, y] ![x + g, y - h] := by
  rcases hh.eq_or_lt with rfl | hh
  · have : ends x g 0 = x + g := by unfold ends; rw [sub_zero, max_eq_left hg]
    rw [this, sub_zero]; exact fun _ _ => le_rfl
  rcases hg.eq_or_lt with rfl | hg
  · have : ends x 0 h = x := by unfold ends; rw [max_eq_right (by linarith), add_zero]
    rw [this, add_zero]
    refine fun φ hφ => ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hφ.1 (by linarith)) hw) _
  rcases hw.eq_or_lt with rfl | hw
  · refine fun φ _ => ?_
    simp
  · exact (pair_iff hw hg hh).2 (hy.trans (by linarith [le_max_left g h]))

theorem let_off_iff (hw : 0 < w) (hh : 0 < h) (hgh : h ≤ g) : Weak univ ![w, w] ![x + g, y - h] ![ends x g h, y] ↔ x + g ≤ y := by
  unfold ends
  rw [max_eq_left (sub_nonneg.2 hgh), trade_weak hw hw (by linarith) (by linarith)]
  constructor
  · rintro ⟨h1, -⟩; linarith
  · intro h1
    refine ⟨by linarith, mul_le_mul_of_nonneg_left ?_ hw.le⟩
    rw [min_eq_left h1]
    linarith

theorem rule {ι τ : Type*} {N : Finset ι} {K : Finset τ} {w x : ι → ℝ} {p h : τ → ℝ} {g : ι → τ → ℝ} (hw : ∀ l ∈ N, 0 ≤ w l) (hp : ∀ t ∈ K, 0 ≤ p t) (hg : ∀ l ∈ N, ∀ t ∈ K, 0 ≤ g l t)
    (hh : ∀ t ∈ K, 0 ≤ h t) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ t ∈ K, ∑ l ∈ N, ∑ l' ∈ N, p t * (w l * w l') * (φ (x l + g l t) + φ (x l' - h t)) ≤ ∑ t ∈ K, ∑ l ∈ N, ∑ l' ∈ N, p t * (w l * w l') * (φ (ends (x l) (g l t) (h t)) + φ (x l')) := by

  have e : ∀ (t : τ) (a b : ι → ℝ), ∑ l ∈ N, ∑ l' ∈ N, p t * (w l * w l') * (a l + b l') = (∑ l' ∈ N, w l') * ∑ l ∈ N, p t * w l * (a l + b l) := fun t a b => by
    have h1 : ∑ l ∈ N, ∑ l' ∈ N, p t * (w l * w l') * (a l + b l') = ∑ l ∈ N, ∑ l' ∈ N, p t * (w l * w l') * a l + ∑ l ∈ N, ∑ l' ∈ N, p t * (w l * w l') * b l' := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun l' _ => by ring
    rw [h1, sum_comm (f := fun l l' => p t * (w l * w l') * b l'), ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_add_distrib, sum_mul]
    exact sum_congr rfl fun l' _ => by ring
  refine sum_le_sum fun t ht => ?_
  rw [e t (fun l => φ (x l + g l t)) fun l' => φ (x l' - h t), e t (fun l => φ (ends (x l) (g l t) (h t))) fun l' => φ (x l')]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun l hl => ?_) (sum_nonneg hw)
  have := pair_of_gain (x := x l) (y := x l) (g := g l t) (h := h t) (mul_nonneg (hp t ht) (hw l hl)) (hg l hl t ht) (hh t ht) (by linarith [hg l hl t ht]) φ hφ
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  linarith

theorem over_ban : x ≤ ends x g h ∧ (x < ends x g h ↔ h < g) := by
  unfold ends
  refine ⟨by linarith [le_max_right (g - h) 0], ⟨fun h1 => ?_, fun h1 => by linarith [le_max_left (g - h) 0]⟩⟩
  by_contra h2
  rw [max_eq_right (by linarith)] at h1
  linarith

theorem cost_splits : ¬ Weak univ (![1, 1] : Fin 2 → ℝ) ![0 + 4 - 2 - 1 / 2, 0] ![0 + 4, 0 - 2] ∧ ¬ Weak univ (![1, 1] : Fin 2 → ℝ) ![0 + 4, 0 - 2] ![0 + 4 - 2 - 1 / 2, 0] := by
  constructor
  · intro h
    have := h.mean
    norm_num at this
  · intro h
    have := weak_iff_caps.1 h 0
    norm_num at this

theorem prefers_iff {W : World} {C : Contract W} {R N : C.Law} (hw : 0 < w) (hg : 0 < g) (hh : 0 < h) (lots : OnLots C (C.welfare R) (C.welfare N) univ ![w, w] ![ends x g h, y] ![x + g, y - h]) :
    C.Prefers R N ↔ y ≤ x + max g h := (prefersP_iff lots).trans (pair_iff hw hg hh)

end Lex.MakeGoodOrStop
