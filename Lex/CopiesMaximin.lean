import Mathlib

namespace Lex.CopiesMaximin

structure Alloc where
  cL : ℝ
  yL : ℝ
  cH : ℝ
  yH : ℝ

noncomputable def UL (A : Alloc) : ℝ := A.cL - A.yL ^ 2 / 2

noncomputable def UH (A : Alloc) : ℝ := A.cH - A.yH ^ 2 / 4

def IC (A : Alloc) : Prop := A.cL - A.yL ^ 2 / 4 ≤ UH A ∧ A.cH - A.yH ^ 2 / 2 ≤ UL A

def Budget (A : Alloc) : Prop := 2 * (A.cL - A.yL) + (A.cH - A.yH) ≤ 0

def Admissible (A : Alloc) : Prop := IC A ∧ Budget A ∧ 0 ≤ A.yL ∧ 0 ≤ A.yH

noncomputable def Astar2 : Alloc := ⟨23 / 25, 4 / 5, 44 / 25, 2⟩

noncomputable def lf : Alloc := ⟨1, 1, 2, 2⟩

noncomputable def util : Alloc := ⟨-1 / 2, 1, 7, 4⟩

noncomputable def fb (τ : ℝ) : Alloc := ⟨1 + τ, 1, 2 - 2 * τ, 2⟩

theorem UL_Astar2 : UL Astar2 = 3 / 5 := by norm_num [UL, Astar2]
theorem UH_Astar2 : UH Astar2 = 19 / 25 := by norm_num [UH, Astar2]
theorem UL_lf : UL lf = 1 / 2 := by norm_num [UL, lf]
theorem UH_lf : UH lf = 1 := by norm_num [UH, lf]
theorem UL_util : UL util = -1 := by norm_num [UL, util]
theorem UH_util : UH util = 3 := by norm_num [UH, util]

theorem Astar2_admissible : Admissible Astar2 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num [UL, UH, Astar2, Budget]

theorem lf_admissible : Admissible lf := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num [UL, UH, lf, Budget]

theorem util_admissible : Admissible util := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num [UL, UH, util, Budget]

theorem maximin_bound {A : Alloc} (hA : Admissible A) : UL A ≤ 3 / 5 ∧ (UL A = 3 / 5 → A = Astar2) := by
  obtain ⟨cL, yL, cH, yH⟩ := A
  obtain ⟨⟨h1, -⟩, h2, -, -⟩ := hA
  simp only [UH, UL, Budget] at h1 h2 ⊢
  have key : cL - yL ^ 2 / 2 + (5 / 12) * (yL - 4 / 5) ^ 2 + (1 / 12) * (yH - 2) ^ 2 ≤ 3 / 5 := by
    nlinarith
  have s1 := sq_nonneg (yL - 4 / 5)
  have s2 := sq_nonneg (yH - 2)
  refine ⟨by nlinarith, fun heq => ?_⟩
  have hyL : (yL - 4 / 5) ^ 2 = 0 := by nlinarith
  have hyH : (yH - 2) ^ 2 = 0 := by nlinarith
  have eL : yL = 4 / 5 := by have := (pow_eq_zero_iff two_ne_zero).1 hyL; linarith
  have eH : yH = 2 := by have := (pow_eq_zero_iff two_ne_zero).1 hyH; linarith
  subst eL eH
  have ecL : cL = 23 / 25 := by nlinarith
  have ecH : cH = 44 / 25 := by nlinarith
  subst ecL ecH
  rfl

def Chooser (φ : ℝ → ℝ) : Prop := Monotone φ ∧ ConcaveOn ℝ Set.univ φ

theorem chooser_min (c : ℝ) : Chooser fun x => min x c :=
  ⟨fun _ _ h => min_le_min_right c h, (concaveOn_id convex_univ).inf (concaveOn_const c convex_univ)⟩

def Beats (B A : Alloc) : Prop :=
  (∀ φ, Chooser φ → φ (UL A) + φ (UH A) ≤ φ (UL B) + φ (UH B)) ∧
    ∃ φ, Chooser φ ∧ φ (UL A) + φ (UH A) < φ (UL B) + φ (UH B)

theorem Astar2_unbeaten {B : Alloc} (hB : Admissible B) : ¬ Beats B Astar2 := by
  rintro ⟨hall, φ, -, hlt⟩
  have h := hall _ (chooser_min (3 / 5))
  simp only [UL_Astar2, UH_Astar2] at h
  have hUL := (maximin_bound hB).1
  rw [min_self, min_eq_right (by norm_num : (3 : ℝ) / 5 ≤ 19 / 25)] at h
  have m1 : min (UL B) (3 / 5) = UL B := min_eq_left hUL
  have m2 : min (UH B) (3 / 5) ≤ 3 / 5 := min_le_right _ _
  have : UL B = 3 / 5 := le_antisymm hUL (by linarith)
  obtain rfl := (maximin_bound hB).2 this
  exact lt_irrefl _ hlt

theorem min_prefers_Astar2 {B : Alloc} (hB : Admissible B) (hne : B ≠ Astar2) :
    min (UL B) (3 / 5) + min (UH B) (3 / 5) < min (UL Astar2) (3 / 5) + min (UH Astar2) (3 / 5) := by
  rw [UL_Astar2, UH_Astar2, min_self, min_eq_right (by norm_num : (3 : ℝ) / 5 ≤ 19 / 25)]
  have hUL := (maximin_bound hB).1
  have hlt : UL B < 3 / 5 := lt_of_le_of_ne hUL fun h => hne ((maximin_bound hB).2 h)
  have m2 : min (UH B) (3 / 5) ≤ 3 / 5 := min_le_right _ _
  rw [min_eq_left hUL]
  linarith

theorem Astar2_transfers : Astar2.cL - Astar2.yL = 3 / 25 ∧ Astar2.yH - Astar2.cH = 6 / 25 := by
  norm_num [Astar2]

theorem outside_segment {A : Alloc} (h : UL A ≤ UL lf) : UL A < UL Astar2 := by
  rw [UL_lf] at h; rw [UL_Astar2]; linarith

theorem fb_admissible {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 12) : Admissible (fb τ) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [UL, UH, fb, Budget] <;> nlinarith

theorem UL_fb (τ : ℝ) : UL (fb τ) = 1 / 2 + τ := by simp only [UL, fb]; ring
theorem UH_fb (τ : ℝ) : UH (fb τ) = 1 - 2 * τ := by simp only [UH, fb]; ring

theorem transfer_unbeaten {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1 / 12) {B : Alloc} (hB : Admissible B) :
    ¬ Beats B (fb τ) := by
  rintro ⟨hall, φ, hφ, hlt⟩
  simp only [UL_fb, UH_fb] at hlt
  obtain ⟨⟨i1, i2⟩, bud, yL0, yH0⟩ := hB
  have hm := hall _ (chooser_min (1 / 2 + τ))
  have hu := hall id ⟨monotone_id, concaveOn_id convex_univ⟩
  simp only [UL_fb, UH_fb, id] at hm hu
  rw [min_self, min_eq_right (by linarith : 1 / 2 + τ ≤ 1 - 2 * τ)] at hm
  have hLB : 1 / 2 + τ ≤ UL B := by
    have := min_le_left (UL B) (1 / 2 + τ)
    have := min_le_right (UH B) (1 / 2 + τ)
    have := min_le_left (UH B) (1 / 2 + τ)
    by_contra hc
    push Not at hc
    rw [min_eq_left hc.le] at hm
    linarith

  unfold UL UH at *
  unfold Budget at bud
  have hcap : B.cH - B.yH ^ 2 / 4 ≤ 2 - 2 * (B.cL - B.yL ^ 2 / 2) := by
    nlinarith [sq_nonneg (B.yL - 1), sq_nonneg (B.yH - 2)]

  have hUH : B.cH - B.yH ^ 2 / 4 ≤ 1 - 2 * τ := by linarith
  have hUHeq : B.cH - B.yH ^ 2 / 4 = 1 - 2 * τ := by linarith
  have hULeq : B.cL - B.yL ^ 2 / 2 = 1 / 2 + τ := by linarith
  rw [hUHeq, hULeq] at hlt
  exact lt_irrefl _ hlt

theorem floor_reading (o : ℝ) :
    min (min (UL Astar2) (UH Astar2)) o = min (3 / 5) o ∧
      ∀ A, Admissible A → min (min (UL A) (UH A)) o ≤ min (3 / 5) o := by
  refine ⟨by rw [UL_Astar2, UH_Astar2, min_eq_left (by norm_num : (3 : ℝ) / 5 ≤ 19 / 25)], fun A hA => ?_⟩
  have := (maximin_bound hA).1
  exact min_le_min_right o ((min_le_left _ _).trans this)

end Lex.CopiesMaximin
