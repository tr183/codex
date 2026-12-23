import Lex.AveragedConvictions

namespace Lex.EveryLot

open Finset Contract FiniteLots AveragedConvictions
open Lex.Checks.TwoOffices (world)

variable {E : Type} [Fintype E] {pG pI : E → ℝ} {wA s wV h a : ℝ}

theorem bad_tells : ∀ s s' : Fin 3, (∀ b : Fin 5, GroupLift.Example.badE s b ↔ GroupLift.Example.badE s' b) → s = s' := by decide

theorem separating {Law : Type} {w : Law → Fin 3 → Fin 5 → ℝ} : (SmallTable.mk w).Separating := fun s s' e =>
  bad_tells s s' fun b => decide_eq_decide.1 (congrFun e b)

theorem apg {Law : Type} {w : Law → Fin 3 → Fin 5 → ℝ} (cap : world.Being → Prop) (l : Law) :
    (SmallTable.mk w).apgProfile cap ((SmallTable.mk w).welfare l) = (SmallTable.mk w).welfare l :=
  apgProfile_of_natureFree (natureFree_of_sep separating cap l)

noncomputable def tab (pG pI : E → ℝ) (wA s wV h : ℝ) (r : E → ℝ) (x : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if x = 0 then lvl pG pI wA s wV h r 0 else lvl pG pI wA s wV h r 2)
  else if b = 1 then (if x = 0 then lvl pG pI wA s wV h r 1 else wV) else 0

theorem averaged (hs : 0 < s) (hh : 0 < h) (G0 : ∀ e, 0 ≤ pG e) (I0 : ∀ e, 0 ≤ pI e) (hG : ∑ e, pG e = 1 / 3)
    (hI : ∑ e, pI e = 2 / 3) (cap : world.Being → Prop) :
    Averaged (SmallTable.mk (tab pG pI wA s wV h)) cap (fun r => r) pG pI 1 1 wA s wV h where
  hs := hs
  hh := hh
  hA := one_pos
  hV := one_pos
  G0 := G0
  I0 := I0
  hG := by rw [hG]; norm_num
  hI := by rw [hI]; norm_num
  feasible := fun _ _ => Set.mem_univ _
  gives := fun r r' _ _ => by
    rw [apg, apg]
    have key : ∀ r (φ : ℝ → ℝ) T, (SmallTable.mk (tab pG pI wA s wV h)).valueP T φ
        ((SmallTable.mk (tab pG pI wA s wV h)).welfare r) =
        3 * ∑ i, AveragedConvictions.wt pG pI 1 1 i * φ (lvl pG pI wA s wV h r i) + (2 * φ wV + 9 * φ 0) := fun r φ T => by
      refine (SmallTable.valueP_eq T φ (tab pG pI wA s wV h r)).trans ?_
      have w0 : AveragedConvictions.wt pG pI 1 1 0 = 1 / 3 := (mul_one _).trans hG
      have w1 : AveragedConvictions.wt pG pI 1 1 1 = 1 / 3 := (mul_one _).trans hG
      have w2 : AveragedConvictions.wt pG pI 1 1 2 = 2 / 3 := (mul_one _).trans hI
      simp only [Fin.sum_univ_three, Fin.sum_univ_five, w0, w1, w2]
      simp [tab]
      ring
    exact ⟨fun _ => 3, fun _ φ => 2 * φ wV + 9 * φ 0, Filter.Eventually.of_forall fun T =>
      ⟨three_pos, fun φ => ⟨key r φ T, key r' φ T⟩⟩⟩

noncomputable def dtab (pG pI : E → ℝ) (a s h : ℝ) (r : E → ℝ) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then dlvl pG pI 4 a s h r 0 else dlvl pG pI 4 a s h r 1

theorem drawn (hs : 0 < s) (hh : 0 < h) (G0 : ∀ e, 0 ≤ pG e) (I0 : ∀ e, 0 ≤ pI e) (cap : world.Being → Prop) :
    Drawn (SmallTable.mk (dtab pG pI a s h)) cap (fun r => r) pG pI 1 4 a s h where
  hs := hs
  hh := hh
  hχ := one_pos
  hn := four_pos
  G0 := G0
  I0 := I0
  feasible := fun _ _ => Set.mem_univ _
  gives := fun r r' _ _ => by
    rw [apg, apg]
    have key : ∀ r (φ : ℝ → ℝ) T, (SmallTable.mk (dtab pG pI a s h)).valueP T φ
        ((SmallTable.mk (dtab pG pI a s h)).welfare r) =
        3 * ∑ i, (![1, 1 * 4] : Fin 2 → ℝ) i * φ (dlvl pG pI 4 a s h r i) + 0 := fun r φ T => by
      refine (SmallTable.valueP_eq T φ (dtab pG pI a s h r)).trans ?_
      simp only [Fin.sum_univ_three, Fin.sum_univ_five, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp [dtab]
      ring
    exact ⟨fun _ => 3, fun _ _ => 0, Filter.Eventually.of_forall fun T => ⟨three_pos, fun φ => ⟨key r φ T, key r' φ T⟩⟩⟩

theorem stronger_exists (hs : 0 < s) (hh : 0 < h) (G0 : ∀ e, 0 ≤ pG e) (I0 : ∀ e, 0 ≤ pI e) (hG : ∑ e, pG e = 1 / 3)
    (hI : ∑ e, pI e = 2 / 3) (cap : world.Being → Prop) {r : E → ℝ} (hr : ∀ e, r e ∈ Set.Icc (0 : ℝ) 1)
    (hj : (SmallTable.mk (tab pG pI wA s wV h)).JustifiedAPG cap r) {e e' : E} (hlt : pG e * pI e' < pG e' * pI e)
    (he : 0 < r e) : r e' = 1 :=
  stronger_first (averaged hs hh G0 I0 hG hI cap) hr hj hlt he

theorem drawn_exists [DecidableEq E] (hs : 0 < s) (hh : 0 < h) (G0 : ∀ e, 0 ≤ pG e) (I0 : ∀ e, 0 ≤ pI e) (cap : world.Being → Prop)
    {r : E → ℝ} (hr : ∀ e, r e ∈ Set.Icc (0 : ℝ) 1) (hj : (SmallTable.mk (dtab pG pI a s h)).JustifiedAPG cap r) {e : E}
    (hp : 0 < pG e + pI e) (he : pG e / (pG e + pI e) ≤ s / (s + h)) : r e = 0 :=
  Drawn.bound (drawn hs hh G0 I0 cap) hr hj hp he

end Lex.EveryLot
