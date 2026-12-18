import Mathlib

namespace Lex.BandFloor

theorem guarantee_ge_iff {ι : Type*} (m : ι → ℝ) (o v : ℝ) (i : ι) :
    min v o ≤ min (m i) o ↔ min v o ≤ m i := by
  constructor
  · intro h; exact h.trans (min_le_left _ _)
  · intro h; exact le_min h (min_le_right _ _)

theorem kept_iff_of_high {ι : Type*} (m : ι → ℝ) {o : ℝ} {i₀ : ι} (hmax : ∀ i, m i ≤ m i₀) (ho : m i₀ ≤ o)
    (i : ι) : min (m i₀) o ≤ min (m i) o ↔ m i = m i₀ := by
  rw [guarantee_ge_iff, min_eq_left ho]
  exact ⟨fun h => le_antisymm (hmax i) h, fun h => h.ge⟩

theorem sustainable_band {ι : Type*} (m : ι → ℝ) (o : ℝ) {i₀ : ι} (hmax : ∀ i, m i ≤ m i₀) :
    ∀ i, min (m i) o ≤ min (m i₀) o :=
  fun i => min_le_min_right o (hmax i)

theorem crossing_unique {f g : ℝ → ℝ} (hf : StrictAnti f) (hg : StrictMono g) {x₀ : ℝ} (h : f x₀ = g x₀)
    (x : ℝ) (hx : x ≠ x₀) : min (f x) (g x) < min (f x₀) (g x₀) := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have := hg hlt
    calc min (f x) (g x) ≤ g x := min_le_right _ _
      _ < g x₀ := this
      _ = min (f x₀) (g x₀) := by rw [h, min_self]
  · have := hf hgt
    calc min (f x) (g x) ≤ f x := min_le_left _ _
      _ < f x₀ := this
      _ = min (f x₀) (g x₀) := by rw [h, min_self]

theorem fine_crossing {wo wp c H : ℝ} (hc : 0 < c) (F : ℝ) (hF : F ≠ (wo - wp + c * H) / (1 + c)) :
    min (wo - F) (wp - c * (H - F)) <
      min (wo - (wo - wp + c * H) / (1 + c)) (wp - c * (H - (wo - wp + c * H) / (1 + c))) := by
  have h1c : (0 : ℝ) < 1 + c := by linarith
  refine crossing_unique (f := fun F => wo - F) (g := fun F => wp - c * (H - F)) ?_ ?_ ?_ F hF
  · intro a b hab; show wo - b < wo - a; linarith
  · intro a b hab; show wp - c * (H - a) < wp - c * (H - b); nlinarith
  · show wo - (wo - wp + c * H) / (1 + c) = wp - c * (H - (wo - wp + c * H) / (1 + c))
    field_simp
    ring

theorem fine_crossing_level {wo wp c H : ℝ} (hc : 0 < c) :
    wo - (wo - wp + c * H) / (1 + c) = (c * wo + wp - c * H) / (1 + c) := by
  have : (1 + c) ≠ 0 := by linarith
  field_simp
  ring

end Lex.BandFloor
