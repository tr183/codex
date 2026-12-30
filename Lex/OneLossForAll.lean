import Lex.OneHarm
import Lex.SmallTable

namespace Lex.OneLossForAll

open Finset Contract FiniteLots

variable {ι : Type*} {P : Finset ι} {v l : ι → ℝ} {a L : ℝ}

theorem one_loss_iff (hv : ∀ i ∈ P, 0 < v i) :
    (∀ φ, Chooser φ → ∑ i ∈ P, v i * φ (a - l i) ≤ (∑ i ∈ P, v i) * φ (a - L)) ↔ (∑ i ∈ P, v i) * L ≤ ∑ i ∈ P, v i * l i := by
  have key := OneHarm.level_weak_iff (P := P) (w := v) (m := a - L) (y := fun i => a - l i) fun i hi => (hv i hi).le
  have e : ∑ i ∈ P, v i * (a - l i) = a * (∑ i ∈ P, v i) - ∑ i ∈ P, v i * l i := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  simp only [Weak, ← sum_mul] at key
  rw [key, e]
  constructor <;> intro h <;> linarith

theorem one_loss_sup_iff (hv : ∀ i ∈ P, 0 < v i) :
    Sup P v (fun _ => a - L) (fun i => a - l i) ↔ (∑ i ∈ P, v i) * L ≤ ∑ i ∈ P, v i * l i ∧ ∃ i ∈ P, l i ≠ L := by
  have e : ∑ i ∈ P, v i * (a - l i) = a * (∑ i ∈ P, v i) - ∑ i ∈ P, v i * l i := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [OneHarm.level_sup_iff hv, e]
  refine and_congr ⟨fun h => by linarith, fun h => by linarith⟩ (exists_congr fun i => and_congr_right fun _ => not_congr ?_)
  exact ⟨fun h => by linarith, fun h => by rw [h]⟩

theorem one_loss_not_beaten (hv : ∀ i ∈ P, 0 < v i) {i : ι} (hi : i ∈ P) (more : L < l i) :
    ¬ ∀ φ, Chooser φ → (∑ i ∈ P, v i) * φ (a - L) ≤ ∑ i ∈ P, v i * φ (a - l i) := by
  intro h
  have h1 := h _ (chooser_min (a - L))
  rw [min_self, sum_mul] at h1
  refine absurd h1 (not_le.2 (sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (min_le_right _ _) (hv j hj).le) ⟨i, hi, ?_⟩))
  exact mul_lt_mul_of_pos_left ((min_le_left _ _).trans_lt (by linarith)) (hv i hi)

theorem tax_beats_fines {A B : (ℝ → ℝ) → ℝ} (hv : ∀ i ∈ P, 0 < v i) (mean : (∑ i ∈ P, v i) * L = ∑ i ∈ P, v i * l i)
    (others : ∀ φ, Chooser φ → A φ ≤ B φ) :
    ∀ φ, Chooser φ → ∑ i ∈ P, v i * φ (a - l i) + A φ ≤ (∑ i ∈ P, v i) * φ (a - L) + B φ := fun φ hφ =>
  add_le_add ((one_loss_iff hv).2 mean.le φ hφ) (others φ hφ)

theorem one_loss_superior_iff {W : World} {C : Contract W} {one differ : C.Law} (hv : ∀ i ∈ P, 0 < v i)
    (hL : OnLots C (C.welfare one) (C.welfare differ) P v (fun _ => a - L) fun i => a - l i) :
    C.Superior one differ ↔ (∑ i ∈ P, v i) * L ≤ ∑ i ∈ P, v i * l i ∧ ∃ i ∈ P, l i ≠ L := by
  rw [superior_iff hL]
  exact one_loss_sup_iff hv

example : ∀ φ, Chooser φ → ∑ i : Fin 4, 1 * φ (5 - ![4, 0, 0, 0] i) + φ 2 ≤ (∑ _i : Fin 4, (1 : ℝ)) * φ (5 - 1) + φ 2 :=
  tax_beats_fines (P := (univ : Finset (Fin 4))) (v := fun _ => 1) (fun _ _ => one_pos) (by simp [Fin.sum_univ_succ]) fun _ _ => le_rfl

example : (SmallTable.mk fun (l : Bool) (_ : Fin 3) (b : Fin 5) => if l then (7 : ℝ) - 1 else 7 - if b = 0 then 5 else 0).Superior true false :=
  (one_loss_superior_iff (P := (univ : Finset (Fin 3 × Fin 5))) (v := fun _ => 1) (a := 7) (L := 1)
    (l := fun i => if i.2 = 0 then 5 else 0) (fun _ _ => one_pos)
    (ExchangeMoves.table_onLots (fun (l : Bool) (_ : Fin 3) (b : Fin 5) => if l then (7 : ℝ) - 1 else 7 - if b = 0 then 5 else 0)
      true false)).2 ⟨by simp [Fintype.sum_prod_type]; norm_num, (0, 0), mem_univ _, by norm_num⟩

example : (¬ ∀ φ, Chooser φ → ∑ i : Fin 2, 1 * φ (9 - ![10, 0] i) ≤ (∑ _i : Fin 2, 1) * φ (9 - 6)) ∧
    ¬ ∀ φ, Chooser φ → (∑ _i : Fin 2, 1) * φ (9 - 6) ≤ ∑ i : Fin 2, 1 * φ (9 - ![10, 0] i) :=
  ⟨fun h => absurd ((one_loss_iff (P := univ) (v := fun _ : Fin 2 => (1 : ℝ)) (fun _ _ => one_pos)).1 h) (by norm_num [Fin.sum_univ_two]),
    one_loss_not_beaten (P := univ) (v := fun _ : Fin 2 => (1 : ℝ)) (fun _ _ => one_pos) (i := 0) (mem_univ _) (by norm_num)⟩

end Lex.OneLossForAll
