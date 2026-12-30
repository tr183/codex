import Lex.BenchmarkGaps
import Lex.BareCaseFacts

namespace Lex.BareEvenBench

open Finset Contract Filter BareVerdicts BareCaseFacts BenchmarkGaps

variable {W : World} {C : Contract W} {odd even : C.Law} {P : Finset W.Being} {full loss cases : W.Being → ℝ} {wr wr' : W.Being → C.State → Prop} {q : ℝ} {m : ℕ}

theorem keep_errs_less (h0 : 0 < q) (h1 : q < 1) (m : ℕ) : (1 - Majority.jury q m) - (1 - evenKeep q m) = tieChance q m / 2 ∧ evenKeep q m > Majority.jury q m := by
  have a := even_avg q m
  have b := even_gap q m
  have c := tieChance_pos h0 h1 m
  constructor <;> linarith

open Classical in

theorem odd_not_superior (h0 : 0 < q) (h1 : q < 1) (hL : ∀ x ∈ P, 0 < loss x) (hcases : ∀ x ∈ P, 0 ≤ cases x)
    (hodd : ∀ x ∈ P, ∀ s, C.welfare odd s x = full x - if wr x s then loss x else 0) (heven : ∀ x ∈ P, ∀ s, C.welfare even s x = full x - if wr' x s then loss x else 0)
    (hr : ∀ x ∈ P, pr C (wr x) = (1 - Majority.jury q m) * cases x) (hr' : ∀ x ∈ P, pr C (wr' x) = (1 - evenKeep q m) * cases x)
    {x₀ : W.Being} (hx₀ : x₀ ∈ P) (hc₀ : 0 < cases x₀) {t : ℝ} (ht : full x₀ - loss x₀ < t)
    (hothers : ∀ s x, x ∉ P → C.welfare even s x < C.welfare odd s x → t ≤ C.welfare even s x) : ¬ C.Superior odd even := by
  have hlt := (keep_errs_less h0 h1 m).2
  refine (undoing_not_superior hL hodd heven (fun x hx => ?_) hx₀ ?_ ht hothers).2.2
  · rw [hr x hx, hr' x hx]; exact mul_le_mul_of_nonneg_right (by linarith) (hcases x hx)
  · rw [hr x₀ hx₀, hr' x₀ hx₀]; exact mul_lt_mul_of_pos_right (by linarith) hc₀

theorem both_stand (ho : odd ∈ C.feasible) (he : even ∈ C.feasible) (only : ∀ k ∈ C.feasible, k = odd ∨ k = even) (hn : ¬ C.Superior odd even)
    {φ : ℝ → ℝ} (hφ : Chooser φ) (hs : ∃ᶠ T in atTop, C.value T φ even < C.value T φ odd) : C.Justified odd ∧ C.Justified even := by
  refine ⟨⟨ho, fun k hk hsup => ?_⟩, he, fun k hk hsup => ?_⟩
  · rcases only k hk with rfl | rfl
    · exact superior_irrefl _ hsup
    · obtain ⟨T, h1, h2⟩ := (hs.and_eventually (hsup.1.apply φ hφ)).exists
      exact absurd h2 (not_le.2 h1)
  · rcases only k hk with rfl | rfl
    · exact hn hsup
    · exact superior_irrefl _ hsup

section Numbers

open Lex.Checks.TwoOffices (world kindT)
open GroupLift.Example (badE)

noncomputable def tab (two : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if s = 0 ∨ (two = false ∧ s = 1) then 4 else 10) else if b = 1 then (if two then 47 else 50) else 20

theorem tab_one (s : Fin 3) : tab false s 0 = 10 - if s = 0 ∨ s = 1 then 6 else 0 := by
  unfold tab; fin_cases s <;> norm_num

theorem tab_two (s : Fin 3) : tab true s 0 = 10 - if s = 0 then 6 else 0 := by
  unfold tab; fin_cases s <;> norm_num

noncomputable abbrev con : Contract world :=
  Assemble.assemble Bool Set.univ
    { State := Fin 3, states := Finset.univ, bad := badE, prob := fun s => if s = 2 then 1 / 2 else 1 / 4
      prob_pos := fun s => by split_ifs <;> norm_num
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindT] at hb }
    (Assemble.Economy.table tab fun _ _ _ h => absurd trivial h)

theorem one_judge : Majority.jury (1 / 2) 0 = 1 / 2 := by
  norm_num [Majority.jury, Majority.tail, Majority.point, Finset.sum_Icc_succ_top]

theorem two_judges : evenKeep (1 / 2) 0 = 3 / 4 := by
  norm_num [evenKeep, Majority.tail, Majority.point, Finset.sum_Icc_succ_top]

theorem one_not_superior : ¬ con.Superior false true := by
  classical
  have hpr : ∀ A : Fin 3 → Prop, pr con A = 1 / 4 * (if A 0 then 1 else 0) + 1 / 4 * (if A 1 then 1 else 0) + 1 / 2 * if A 2 then 1 else 0 := fun A => by
    show ∑ s : Fin 3, (if s = 2 then (1 / 2 : ℝ) else 1 / 4) * _ = _
    rw [Fin.sum_univ_three]; norm_num
  refine odd_not_superior (C := con) (odd := false) (even := true) (q := 1 / 2) (m := 0) (P := ({0} : Finset (Fin 5))) (full := fun _ => 10) (loss := fun _ => 6) (cases := fun _ => 1)
    (wr := fun _ s => s = (0 : Fin 3) ∨ s = (1 : Fin 3)) (wr' := fun _ s => s = (0 : Fin 3)) (by norm_num) (by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun x hx s => ?_) (fun x hx s => ?_)
    (fun x _ => ?_) (fun x _ => ?_) (Finset.mem_singleton_self _) (by norm_num) (t := 20) (by norm_num) fun s x hx _ => ?_
  · rw [Finset.mem_singleton] at hx; subst hx
    exact (tab_one s).trans (by congr)
  · rw [Finset.mem_singleton] at hx; subst hx
    exact (tab_two s).trans (by congr)
  · rw [hpr, one_judge, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl), ite_eq_right (by decide : ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1))]; norm_num
  · rw [hpr, two_judges, ite_eq_left rfl, ite_eq_right (by decide : ¬ ((1 : Fin 3) = 0)), ite_eq_right (by decide : ¬ ((2 : Fin 3) = 0))]; norm_num
  · rw [Finset.mem_singleton] at hx
    show 20 ≤ tab true s x
    unfold tab; rw [ite_eq_right hx]; split_ifs <;> norm_num at *

example : con.Justified false ∧ con.Justified true := by
  refine both_stand trivial trivial (fun k _ => by cases k; exacts [Or.inl rfl, Or.inr rfl]) one_not_superior chooser_id (Eventually.frequently ?_)
  have ho : ∀ (s : con.State) (b : world.Being), b ∉ ({0, 1} : Finset (Fin 5)) → con.welfare true s b = con.welfare false s b := fun s b hb => by
    have h : ¬ (b = (0 : Fin 5) ∨ b = (1 : Fin 5)) := fun h => hb (by simpa using h)
    rw [not_or] at h
    show tab true s b = tab false s b
    simp [tab, h.1, h.2]
  have hn : BareAnyTwo.net con ({0, 1} : Finset (Fin 5)) (con.welfare true) (con.welfare false) = -3 / 2 := by
    unfold BareAnyTwo.net
    rw [Finset.sum_product]
    show ∑ s : Fin 3, ∑ b ∈ ({0, 1} : Finset (Fin 5)), (if s = 2 then (1 / 2 : ℝ) else 1 / 4) * 1 * (tab true s b - tab false s b) = -3 / 2
    rw [Fin.sum_univ_three, Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; norm_num [tab]
  filter_upwards [BareAnyTwo.value_id_sub (C := con) (l := false) (l' := true) ho] with T hT
  rw [hn] at hT; linarith

end Numbers

end Lex.BareEvenBench

#print axioms Lex.BareEvenBench.keep_errs_less
#print axioms Lex.BareEvenBench.odd_not_superior
#print axioms Lex.BareEvenBench.both_stand
