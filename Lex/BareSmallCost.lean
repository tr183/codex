import Lex.EveryLot
import Lex.WiderPayers
import Lex.HigherMinimum

namespace Lex.BareSmallCost

open Finset Contract FiniteLots

variable {J : Type*} [Fintype J] {r x d : ℝ} {m c : J → ℝ}

def wt (r : ℝ) : Option J → ℝ := fun o => o.elim r fun _ => 1

def lev (u : ℝ) (v : J → ℝ) : Option J → ℝ := fun o => o.elim u v

theorem small_cost_sup (hr : 0 < r) (hdx : d < x) (hc : ∀ j, 0 ≤ c j) (hstart : ∀ j, x ≤ m j) (hend : ∀ j, d ≤ m j - c j)
    (htot : ∑ j, c j < r * (x - d)) :
    Sup univ (wt r) (lev x fun j => m j - c j) (lev d m) := by
  refine WiderPayers.wider_sup (fun o _ => ?_) (fun i _ hi j _ hj => ?_) ?_
  · cases o <;> simp [wt, hr.le]
  · rcases i with _ | i <;> rcases j with _ | j <;> simp only [lev, Option.elim] at hi hj ⊢
    · linarith
    · exact ⟨hstart j, hend j⟩
    · linarith
    · linarith [hc i]
  · simp only [Fintype.sum_option, wt, lev, Option.elim, one_mul, sum_sub_distrib]
    linarith

theorem small_cost_superior {W : World} {C : Contract W} {u v : C.State → W.Being → ℝ} (hr : 0 < r) (hdx : d < x)
    (hc : ∀ j, 0 ≤ c j) (hstart : ∀ j, x ≤ m j) (hend : ∀ j, d ≤ m j - c j) (htot : ∑ j, c j < r * (x - d))
    (h : OnLots C u v univ (wt r) (lev x fun j => m j - c j) (lev d m)) : SuperiorP C u v :=
  (superiorP_iff h).2 (small_cost_sup hr hdx hc hstart hend htot)

theorem dear_not_rejected (hr : 0 < r) (hdx : d < x) (hend : ∀ j, d < m j - c j) :
    ¬ Sup univ (wt r) (lev d m) (lev x fun j => m j - c j) := by
  refine HigherMinimum.Higher.not_sup ⟨fun o _ => ?_, none, mem_univ _, fun o _ => ?_⟩
  · cases o <;> simp [wt, hr]
  · cases o <;> simp only [lev, Option.elim]
    · exact hdx
    · exact hend _

example : Sup univ (wt (3 / 100)) (lev 10 fun _ : Fin 2 => 12 - 1 / 10) (lev 0 fun _ => 12) :=
  small_cost_sup (c := fun _ => 1 / 10) (by norm_num) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (by simp; norm_num)

example : Sup univ (wt (1 / 2)) (lev 8 fun _ : Fin 1 => 10 - 2) (lev 2 fun _ => 10) :=
  small_cost_sup (c := fun _ => 2) (by norm_num) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (by simp; norm_num)

example : ¬ Sup univ (wt (1 / 10)) (lev 0 fun _ : Fin 1 => 10) (lev 10 fun _ => 10 - 2) :=
  dear_not_rejected (c := fun _ => 2) (by norm_num) (by norm_num) (fun _ => by norm_num)

theorem lot_for_order : Sup univ ![1, 3 / 5] ![-(12 / 7), -(12 / 7)] ![-3, 0] := by
  refine WiderPayers.wider_sup (fun i _ => ?_) (fun i _ hi j _ hj => ?_) ?_
  · fin_cases i <;> norm_num
  · fin_cases i <;> fin_cases j <;> first | (norm_num at hi; done) | (norm_num at hj; done) | norm_num
  · norm_num [Fin.sum_univ_two]

theorem order_not_refused : ¬ Sup univ ![1, 3 / 5] ![0, -4] ![-3, 0] := by
  refine HigherMinimum.Higher.not_sup ⟨fun i _ => ?_, 1, mem_univ _, fun j _ => ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases j <;> norm_num

theorem delay_not_preferred {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {i : ι} {e : ℝ} (hw : ∀ j ∈ P, 0 < w j) (hi : i ∈ P)
    (he : 0 < e) (hlow : ∀ j ∈ P, x i ≤ x j) (hwait : y i = x i - e) : ¬ Sup P w y x :=
  HigherMinimum.Higher.not_sup ⟨hw, i, hi, fun j hj => by have := hlow j hj; linarith⟩

theorem no_way_back {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : ¬ Sup univ (![q, 1 - q] : Fin 2 → ℝ) ![2, 9] ![5, 5] :=
  HigherMinimum.Higher.not_sup ⟨fun j _ => by fin_cases j <;> simp <;> linarith, 0, mem_univ _, fun j _ => by fin_cases j <;> norm_num⟩

namespace Example
open Checks.TwoOffices (world)

noncomputable def tab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if s = 0 ∧ l = false then 0 else 10) else if b = 1 ∨ b = 2 then (if l then 12 - 1 / 10 else 12) else 10

theorem onLots : OnLots (SmallTable.mk tab) ((SmallTable.mk tab).welfare true) ((SmallTable.mk tab).welfare false) univ
    (wt (1 / 3)) (lev 10 fun _ : Fin 2 => 12 - 1 / 10) (lev 0 fun _ => 12) := by
  refine ⟨fun _ => 3, fun _ φ => 8 * φ 10, Filter.Eventually.of_forall fun T => ⟨three_pos, fun φ => ⟨?_, ?_⟩⟩⟩
  · refine (SmallTable.valueP_eq T φ (tab true)).trans ?_
    simp [Fin.sum_univ_five, Fintype.sum_option, tab, wt, lev]
    ring
  · refine (SmallTable.valueP_eq T φ (tab false)).trans ?_
    simp [Fin.sum_univ_three, Fin.sum_univ_five, Fintype.sum_option, tab, wt, lev]
    ring

theorem in_contract : SuperiorP (SmallTable.mk tab) ((SmallTable.mk tab).welfare true) ((SmallTable.mk tab).welfare false) :=
  small_cost_superior (c := fun _ => 1 / 10) (by norm_num) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (by simp; norm_num) onLots

end Example

end Lex.BareSmallCost

#print axioms Lex.BareSmallCost.small_cost_sup
#print axioms Lex.BareSmallCost.small_cost_superior
#print axioms Lex.BareSmallCost.dear_not_rejected
#print axioms Lex.BareSmallCost.lot_for_order
#print axioms Lex.BareSmallCost.order_not_refused
#print axioms Lex.BareSmallCost.delay_not_preferred
#print axioms Lex.BareSmallCost.no_way_back
#print axioms Lex.BareSmallCost.Example.in_contract
