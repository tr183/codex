import Lex.ExchangeMoves
import Lex.SureTable

namespace Lex.FixedDread

open Finset Contract FiniteLots

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ}

theorem loss_le_gap (hw : ∀ i ∈ P, 0 ≤ w i) {v : ι} (hv : v ∈ P) (hwv : 0 < w v) {l g : ℝ} (kill : x v ≤ y v - l)
    (low : ∀ i ∈ P, y v - g ≤ y i) (hW : Weak P w x y) : l ≤ g := by
  have hcap := weak_iff_caps.1 hW (y v - g)
  have hx : y v - g ≤ x v := by
    by_contra hlt
    have hlt := not_le.1 hlt
    refine absurd hcap (not_le.2 (Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi))
      ⟨v, hv, mul_lt_mul_of_pos_left ?_ hwv⟩))
    · rw [min_eq_right (low i hi)]; exact min_le_right _ _
    · rw [min_eq_right (low v hv), min_eq_left hlt.le]; exact hlt
  linarith

theorem dread_bound_many (hw : ∀ i ∈ P, 0 ≤ w i) {V : Finset ι} (hV : V ⊆ P) (hwV : ∀ v ∈ V, 0 < w v)
    {t h g S : ι → ℝ} {T : ℝ} (hh : ∀ v ∈ V, 0 < h v) (hS : ∀ v ∈ V, 0 ≤ S v - w v * h v)
    (kill : ∀ v ∈ V, x v ≤ y v - t v * h v) (low : ∀ v ∈ V, ∀ i ∈ P, y v - g v ≤ y i)
    (total : ∑ i ∈ P, w i * x i ≤ ∑ i ∈ P, w i * y i + ∑ v ∈ V, t v * (S v - w v * h v) - T) (hW : Weak P w x y) :
    T ≤ ∑ v ∈ V, g v / h v * (S v - w v * h v) := by
  have h2 : T ≤ ∑ v ∈ V, t v * (S v - w v * h v) := by linarith [hW.mean]
  refine h2.trans (Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_right ?_ (hS v hv))
  rw [le_div_iff₀ (hh v hv)]
  exact loss_le_gap hw (hV hv) (hwV v hv) (kill v hv) (low v hv) hW

theorem dread_bound (hw : ∀ i ∈ P, 0 ≤ w i) {v : ι} (hv : v ∈ P) (hwv : 0 < w v) {t h g S T : ℝ} (hh : 0 < h)
    (hS : 0 ≤ S - w v * h) (kill : x v ≤ y v - t * h) (low : ∀ i ∈ P, y v - g ≤ y i)
    (total : ∑ i ∈ P, w i * x i ≤ ∑ i ∈ P, w i * y i + t * (S - w v * h) - T) (hW : Weak P w x y) :
    T * h ≤ g * (S - w v * h) := by
  have h1 : t * h ≤ g := loss_le_gap hw hv hwv kill low hW
  have h2 : T ≤ t * (S - w v * h) := by linarith [hW.mean]
  calc T * h ≤ t * (S - w v * h) * h := mul_le_mul_of_nonneg_right h2 hh.le
    _ = t * h * (S - w v * h) := by ring
    _ ≤ g * (S - w v * h) := mul_le_mul_of_nonneg_right h1 hS

theorem not_sup_of_dread (hw : ∀ i ∈ P, 0 ≤ w i) {v : ι} (hv : v ∈ P) (hwv : 0 < w v) {t h g S T : ℝ} (hh : 0 < h)
    (hS : 0 ≤ S - w v * h) (kill : x v ≤ y v - t * h) (low : ∀ i ∈ P, y v - g ≤ y i)
    (total : ∑ i ∈ P, w i * x i ≤ ∑ i ∈ P, w i * y i + t * (S - w v * h) - T) (hT : g * (S - w v * h) < T * h) :
    ¬ Sup P w x y := fun hs => absurd (dread_bound hw hv hwv hh hS kill low total hs.1) (not_le.2 hT)

theorem not_superiorAPG_of_dread {W : World} {C : Contract W} {cap : W.Being → Prop} {permit ban : C.Law}
    (hon : OnLots C (C.apgProfile cap (C.welfare permit)) (C.apgProfile cap (C.welfare ban)) P w x y)
    (hw : ∀ i ∈ P, 0 ≤ w i) {v : ι} (hv : v ∈ P) (hwv : 0 < w v) {t h g S T : ℝ} (hh : 0 < h)
    (hS : 0 ≤ S - w v * h) (kill : x v ≤ y v - t * h) (low : ∀ i ∈ P, y v - g ≤ y i)
    (total : ∑ i ∈ P, w i * x i ≤ ∑ i ∈ P, w i * y i + t * (S - w v * h) - T) (hT : g * (S - w v * h) < T * h) :
    ¬ C.SuperiorAPG cap permit ban := by
  rw [superiorAPG_iff, superiorP_iff hon]
  exact not_sup_of_dread hw hv hwv hh hS kill low total hT

theorem loss_le_gain_below (hw : ∀ i ∈ P, 0 ≤ w i) {V : Finset ι} (hV : V ⊆ P) {c : ℝ} (at_ : ∀ v ∈ V, y v ≤ c)
    (kill : ∀ v ∈ V, x v ≤ y v) (hW : Weak P w x y) :
    ∑ v ∈ V, w v * (y v - x v) ≤ ∑ i ∈ P, if y i < c ∧ y i < x i then w i * (x i - y i) else 0 := by
  classical
  have h := weak_iff_caps.1 hW c
  have key : ∀ i ∈ P, w i * min (x i) c + (if i ∈ V then w i * (y i - x i) else 0) ≤
      w i * min (y i) c + if y i < c ∧ y i < x i then w i * (x i - y i) else 0 := by
    intro i hi
    have hwi := hw i hi
    by_cases hv : i ∈ V
    · rw [ite_eq_left hv, ite_eq_right (fun hh => absurd hh.2 (not_lt.2 (kill i hv))), min_eq_left (at_ i hv),
        min_eq_left ((kill i hv).trans (at_ i hv))]
      linarith
    · rw [ite_eq_right hv, add_zero]
      by_cases hh : y i < c ∧ y i < x i
      · rw [ite_eq_left hh, min_eq_left hh.1.le]
        have := mul_le_mul_of_nonneg_left (min_le_left (x i) c) hwi
        linarith
      · rw [ite_eq_right hh, add_zero]
        refine mul_le_mul_of_nonneg_left ?_ hwi
        rcases lt_or_ge (y i) c with h1 | h1
        · exact min_le_min_right _ (not_lt.1 fun h2 => hh ⟨h1, h2⟩)
        · rw [min_eq_right h1]; exact min_le_right _ _
  have hs := sum_le_sum key
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, inter_eq_right.2 hV] at hs
  linarith

theorem not_sup_of_gain_below (hw : ∀ i ∈ P, 0 ≤ w i) {V : Finset ι} (hV : V ⊆ P) {c : ℝ} (at_ : ∀ v ∈ V, y v ≤ c)
    (kill : ∀ v ∈ V, x v ≤ y v) (less : (∑ i ∈ P, if y i < c ∧ y i < x i then w i * (x i - y i) else 0) <
      ∑ v ∈ V, w v * (y v - x v)) : ¬ Sup P w x y :=
  fun hs => absurd (loss_le_gain_below hw hV at_ kill hs.1) (not_le.2 less)

theorem not_superiorAPG_of_gain_below {W : World} {C : Contract W} {cap : W.Being → Prop} {permit ban : C.Law}
    (hon : OnLots C (C.apgProfile cap (C.welfare permit)) (C.apgProfile cap (C.welfare ban)) P w x y)
    (hw : ∀ i ∈ P, 0 ≤ w i) {V : Finset ι} (hV : V ⊆ P) {c : ℝ} (at_ : ∀ v ∈ V, y v ≤ c) (kill : ∀ v ∈ V, x v ≤ y v)
    (less : (∑ i ∈ P, if y i < c ∧ y i < x i then w i * (x i - y i) else 0) < ∑ v ∈ V, w v * (y v - x v)) :
    ¬ C.SuperiorAPG cap permit ban := by
  rw [superiorAPG_iff, superiorP_iff hon]
  exact not_sup_of_gain_below hw hV at_ kill less

section Numbers

noncomputable def permitted (t f : ℝ) : Fin 3 → ℝ := ![-1 + t - f, -1 + t - f, 0 - t * (3 / 2) - f]

example {t f : ℝ} (hf : 1 / 9 < f) : ¬ Sup univ (fun _ => 1) (permitted t f) ![-1, -1, 0] := by
  refine not_sup_of_dread (v := 2) (t := t) (h := 3 / 2) (g := 1) (S := 2) (T := 3 * f) (fun _ _ => zero_le_one)
    (mem_univ _) one_pos (by norm_num) (by norm_num) ?_ ?_ ?_ (by linarith)
  · simp [permitted]; linarith
  · intro i _; fin_cases i <;> simp
  · simp [permitted, Fin.sum_univ_three]; linarith

example : Sup univ (fun _ => 1) (permitted (3 / 5) (1 / 10)) ![-1, -1, 0] := by
  refine ⟨ExchangeMoves.exchange_weak (fun _ _ => zero_le_one) ?_ ?_, _, chooser_min (-1 / 2), ?_⟩
  · intro i _ j _ hg hl
    fin_cases i <;> fin_cases j <;> simp [permitted] at hg hl ⊢ <;>
      first | (norm_num; done) | linarith
  · simp [permitted, Fin.sum_univ_three]; norm_num
  · simp [permitted, Fin.sum_univ_three]; norm_num

noncomputable def lossT (t : ℝ) (i : Fin 22) : ℝ := if i = 0 then -2 + 2 * t else if i = 1 then -(3 * t) - (1 - t) / 5 else -(1 - t) / 5

example {t : ℝ} (ht : 0 < t) : ¬ Sup univ (fun _ => 1) (lossT t) (lossT 0) := by
  have e0 : ∀ i : Fin 22, i ≠ 0 → lossT 0 i = -1 / 5 := fun i hi => by
    unfold lossT; rw [ite_eq_right hi]; split_ifs <;> norm_num
  have e1 : ∑ i : Fin 22, (if lossT 0 i < -1 / 5 ∧ lossT 0 i < lossT t i then 1 * (lossT t i - lossT 0 i) else 0) = 2 * t := by
    rw [Finset.sum_eq_single 0 (fun i _ hi => ite_eq_right fun h => absurd h.1 (by rw [e0 i hi]; exact lt_irrefl _))
      (fun h => absurd (mem_univ _) h)]
    unfold lossT
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left ⟨by norm_num, by linarith⟩]; ring
  refine not_sup_of_gain_below (V := {1}) (c := -1 / 5) (fun _ _ => zero_le_one) (subset_univ _) ?_ ?_ ?_
  · intro v hv; rw [mem_singleton.1 hv, e0 1 (by decide)]
  · intro v hv; rw [mem_singleton.1 hv, e0 1 (by decide)]; unfold lossT
    rw [ite_eq_right (by decide), ite_eq_left rfl]; linarith
  · rw [e1, sum_singleton, e0 1 (by decide)]; unfold lossT
    rw [ite_eq_right (by decide), ite_eq_left rfl]; linarith

example : ∑ i, lossT 1 i = -3 ∧ ∑ i, lossT 0 i = -(31 / 5) := by
  constructor
  · simp [lossT, Fin.sum_univ_succ]
  · simp [lossT, Fin.sum_univ_succ]; norm_num

example : (1 : ℝ) / 5 ≤ 2 / 3 := by
  have h := dread_bound_many (P := (univ : Finset (Fin 4))) (w := fun _ => 1) (x := ![-9 / 20, -9 / 20, -1 / 2, -1 / 2])
    (y := ![-1, -1, 0, 0]) (V := {2, 3}) (t := fun _ => 3 / 10) (h := fun _ => 3 / 2) (g := fun _ => 1) (S := fun _ => 2)
    (T := 1 / 5) (fun _ _ => zero_le_one) (subset_univ _) (fun _ _ => one_pos) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) ?_ ?_ ?_ ?_
  · refine h.trans (le_of_eq ?_)
    rw [Finset.sum_pair (by decide)]; norm_num
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp <;> norm_num
  · intro v hv i _
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> fin_cases i <;> simp
  · rw [Finset.sum_pair (by decide)]; simp [Fin.sum_univ_four]; norm_num
  · refine ExchangeMoves.exchange_weak (fun _ _ => zero_le_one) ?_ ?_
    · intro i _ j _ hg hl
      fin_cases i <;> fin_cases j <;> simp at hg hl ⊢ <;>
        first | (norm_num; done) | (norm_num at hg; done) | norm_num at hl
    · simp [Fin.sum_univ_four]; norm_num

example (cap : Lex.Checks.TwoOffices.world.Being → Prop) :
    ¬ (SureTable.con fun (l : Bool) => if l then ![-7 / 10, -7 / 10, -19 / 20, -1 / 5, -1 / 5] else ![-1, -1, 0, 0, 0]).SuperiorAPG
      cap true false := by
  refine not_superiorAPG_of_dread (SureTable.onLots cap true false) (v := (2 : Fin 5)) (t := 1 / 2) (h := 3 / 2) (g := 1)
    (S := 2) (T := 1) (fun _ _ => zero_le_one) (mem_univ _) one_pos (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num)
  · simp; norm_num
  · intro i _; fin_cases i <;> simp
  · simp [Fin.sum_univ_five]; norm_num

end Numbers

end Lex.FixedDread
