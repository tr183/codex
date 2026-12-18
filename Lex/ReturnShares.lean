import Mathlib

namespace Lex.ReturnShares

open Finset

section Supergradient

variable {φ : ℝ → ℝ}

noncomputable def sg (φ : ℝ → ℝ) (a : ℝ) : ℝ :=
  sInf ((fun x => (φ a - φ x) / (a - x)) '' Set.Iio a)

theorem chord_anti (hφ : ConcaveOn ℝ Set.univ φ) {x a y : ℝ} (hxa : x < a) (hay : a < y) :
    (φ y - φ a) / (y - a) ≤ (φ a - φ x) / (a - x) :=
  hφ.slope_anti_adjacent (Set.mem_univ x) (Set.mem_univ y) hxa hay

theorem bdd (hφ : ConcaveOn ℝ Set.univ φ) (a : ℝ) :
    BddBelow ((fun x => (φ a - φ x) / (a - x)) '' Set.Iio a) := by
  refine ⟨(φ (a + 1) - φ a) / (a + 1 - a), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact chord_anti hφ hx (by linarith)

theorem sg_le_chord (hφ : ConcaveOn ℝ Set.univ φ) {x a : ℝ} (hxa : x < a) :
    sg φ a ≤ (φ a - φ x) / (a - x) :=
  csInf_le (bdd hφ a) ⟨x, hxa, rfl⟩

theorem chord_le_sg (hφ : ConcaveOn ℝ Set.univ φ) {a y : ℝ} (hay : a < y) :
    (φ y - φ a) / (y - a) ≤ sg φ a := by
  refine le_csInf (Set.nonempty_Iio.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact chord_anti hφ hx hay

theorem supergrad (hφ : ConcaveOn ℝ Set.univ φ) (a x : ℝ) : φ x ≤ φ a + sg φ a * (x - a) := by
  rcases lt_trichotomy x a with h | rfl | h
  · have h1 := sg_le_chord hφ h
    have hpos : 0 < a - x := by linarith
    rw [le_div_iff₀ hpos] at h1
    nlinarith
  · simp
  · have h1 := chord_le_sg hφ h
    have hpos : 0 < x - a := by linarith
    rw [div_le_iff₀ hpos] at h1
    nlinarith

theorem sg_anti (hφ : ConcaveOn ℝ Set.univ φ) {a a' : ℝ} (h : a ≤ a') : sg φ a' ≤ sg φ a := by
  rcases h.lt_or_eq with h | rfl
  · exact (sg_le_chord hφ h).trans (chord_le_sg hφ h)
  · exact le_rfl

end Supergradient

section Level

variable {ι : Type*} (s : Finset ι) (b r : ι → ℝ) (L R : ℝ)

theorem level_ge {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hsum : ∑ i ∈ s, r i = ∑ i ∈ s, max 0 (L - b i)) :
    ∑ i ∈ s, φ (b i + r i) ≤ ∑ i ∈ s, φ (max (b i) L) := by
  have hterm : ∀ i ∈ s, φ (b i + r i) ≤
      φ (max (b i) L) + sg φ L * ((b i + r i) - max (b i) L) := by
    intro i hi
    have h1 := supergrad hφ (max (b i) L) (b i + r i)
    rcases le_total (b i) L with h | h
    · rw [max_eq_right h] at h1 ⊢; exact h1
    · rw [max_eq_left h] at h1 ⊢
      have h2 := sg_anti hφ h
      have h3 : b i + r i - b i = r i := by ring
      rw [h3] at h1 ⊢
      nlinarith [hr i hi]
  have hz : ∑ i ∈ s, ((b i + r i) - max (b i) L) = 0 := by
    have e : ∀ i, (b i + r i) - max (b i) L = r i - max 0 (L - b i) := by
      intro i
      rcases le_total (b i) L with h | h
      · rw [max_eq_right h, max_eq_right (by linarith : (0 : ℝ) ≤ L - b i)]; ring
      · rw [max_eq_left h, max_eq_left (by linarith : L - b i ≤ 0)]; ring
    simp only [e, sum_sub_distrib, hsum, sub_self]
  calc ∑ i ∈ s, φ (b i + r i)
      ≤ ∑ i ∈ s, (φ (max (b i) L) + sg φ L * ((b i + r i) - max (b i) L)) := sum_le_sum hterm
    _ = ∑ i ∈ s, φ (max (b i) L) := by rw [sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]

theorem level_strict (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i = ∑ i ∈ s, max 0 (L - b i))
    (hne : ∃ i ∈ s, b i + r i ≠ max (b i) L) :
    ∑ i ∈ s, min (b i + r i) L < ∑ i ∈ s, min (max (b i) L) L := by
  have hle : ∀ i ∈ s, min (b i + r i) L ≤ min (max (b i) L) L := fun i _ => by
    rw [min_eq_right (le_max_right _ _)]; exact min_le_right _ _

  have hbelow : ∃ i ∈ s, b i + r i < L := by
    by_contra hc
    push Not at hc

    have hge : ∀ i ∈ s, max (b i) L ≤ b i + r i := fun i hi =>
      max_le (by linarith [hr i hi]) (hc i hi)
    have htot : ∑ i ∈ s, (b i + r i) = ∑ i ∈ s, max (b i) L := by
      have e : ∀ i, max (b i) L = b i + max 0 (L - b i) := by
        intro i
        rcases le_total (b i) L with h | h
        · rw [max_eq_right h, max_eq_right (by linarith : (0 : ℝ) ≤ L - b i)]; ring
        · rw [max_eq_left h, max_eq_left (by linarith : L - b i ≤ 0)]; ring
      simp only [e, sum_add_distrib, hsum]
    obtain ⟨i, hi, hne'⟩ := hne
    have := (sum_eq_sum_iff_of_le hge).1 htot.symm i hi
    exact hne' this.symm
  obtain ⟨i, hi, hlt⟩ := hbelow
  refine sum_lt_sum hle ⟨i, hi, ?_⟩
  rw [min_eq_left hlt.le, min_eq_right (le_max_right _ _)]
  exact hlt

theorem level_exists (hs : s.Nonempty) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L, ∑ i ∈ s, max 0 (L - b i) = R := by
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image b hs
  set g : ℝ → ℝ := fun L => ∑ i ∈ s, max 0 (L - b i) with hg
  have hcont : Continuous g := by simp only [hg]; fun_prop
  have g0 : g (b j) = 0 := by
    simp only [hg]
    exact sum_eq_zero fun i hi => max_eq_left (by linarith [hmin i hi])
  have g1 : R ≤ g (b j + R) := by
    simp only [hg]
    calc R = max 0 (b j + R - b j) := by rw [max_eq_right (by linarith)]; ring
      _ ≤ ∑ i ∈ s, max 0 (b j + R - b i) :=
        single_le_sum (f := fun i => max 0 (b j + R - b i)) (fun i _ => le_max_left _ _) hj
  obtain ⟨L, -, hL⟩ := intermediate_value_Icc (by linarith : b j ≤ b j + R) hcont.continuousOn
    (show R ∈ Set.Icc (g (b j)) (g (b j + R)) from ⟨by rw [g0]; exact hR, g1⟩)
  exact ⟨L, hL⟩

end Level

end Lex.ReturnShares
