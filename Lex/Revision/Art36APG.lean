import Lex.Basic

namespace Lex.Revision.Art36APG

open Lex

def original : Fin 2 → Fin 2 → ℝ := ![![0, 4], ![4, 0]]

def reliefSym : Fin 2 → Fin 2 → ℝ := ![![2, 2], ![2, 2]]

def reliefAsym : Fin 2 → Fin 2 → ℝ := ![![2, 2], ![4, 0]]

noncomputable def mean (w : Fin 2 → Fin 2 → ℝ) (h : Fin 2) : ℝ := (w 0 h + w 1 h) / 2

noncomputable def branch (w : Fin 2 → Fin 2 → ℝ) (s : Fin 2) (φ : ℝ → ℝ) : ℝ := (φ (w s 0) + φ (w s 1)) / 2

noncomputable def founding (w : Fin 2 → Fin 2 → ℝ) (φ : ℝ → ℝ) : ℝ := (φ (mean w 0) + φ (mean w 1)) / 2

theorem mid {φ : ℝ → ℝ} (hφ : Chooser φ) (x y : ℝ) : (φ x + φ y) / 2 ≤ φ ((x + y) / 2) := by
  have := hφ.2.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at this
  have e : 1 / 2 * x + 1 / 2 * y = (x + y) / 2 := by ring
  rw [e] at this
  linarith

theorem founding_eq_of_means {w w' : Fin 2 → Fin 2 → ℝ} (h : ∀ i, mean w i = mean w' i) (φ : ℝ → ℝ) :
    founding w φ = founding w' φ := by
  simp only [founding, h]

theorem sym_founding_tie (φ : ℝ → ℝ) : founding reliefSym φ = founding original φ :=
  founding_eq_of_means (fun i => by fin_cases i <;> norm_num [mean, reliefSym, original]) φ

theorem sym_expost_weak {φ : ℝ → ℝ} (hφ : Chooser φ) (s : Fin 2) : branch original s φ ≤ branch reliefSym s φ := by
  have h := mid hφ 0 4
  have h' := mid hφ 4 0
  norm_num at h h'
  fin_cases s <;> norm_num [branch, original, reliefSym] <;> linarith

theorem asym_noncrossing : original 0 0 ≤ original 0 1 ∧ reliefAsym 0 0 ≤ reliefAsym 0 1 := by
  norm_num [original, reliefAsym]

theorem asym_expost_weak {φ : ℝ → ℝ} (hφ : Chooser φ) (s : Fin 2) : branch original s φ ≤ branch reliefAsym s φ := by
  have h := mid hφ 0 4
  norm_num at h
  fin_cases s <;> norm_num [branch, original, reliefAsym] <;> linarith

theorem asym_expost_strict : branch original 0 (fun x => min x 2) < branch reliefAsym 0 (fun x => min x 2) := by
  norm_num [branch, original, reliefAsym]

theorem asym_means : mean original 0 = 2 ∧ mean original 1 = 2 ∧ mean reliefAsym 0 = 3 ∧ mean reliefAsym 1 = 1 := by
  norm_num [mean, original, reliefAsym]

theorem asym_founding_weak {φ : ℝ → ℝ} (hφ : Chooser φ) : founding reliefAsym φ ≤ founding original φ := by
  have h := mid hφ 3 1
  norm_num at h
  norm_num [founding, mean, original, reliefAsym]
  linarith

theorem asym_founding_strict : founding reliefAsym (fun x => min x 2) < founding original (fun x => min x 2) := by
  norm_num [founding, mean, original, reliefAsym]

end Lex.Revision.Art36APG
