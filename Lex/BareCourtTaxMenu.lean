import Lex.BareCourtTax
import Lex.BareLayers

namespace Lex.BareCourtTaxMenu

open Finset Contract Filter BareAnyTwo BareReform BareVerdicts BareTaxByClass BareCaseFacts BareCourtMenu BareLayers

variable {W : World} {C : Contract W} {l : C.Law}

theorem menu_by_class (hl : l ∈ C.feasible) {B : Set C.Law} {S : C.Law → Finset W.Being}
    (hB : ∀ k ∈ C.feasible, k ∈ B → PaidByClass C l k ∨
      ((∀ s x, x ∉ S k → C.welfare k s x = C.welfare l s x) ∧ net C (S k) (C.welfare k) (C.welfare l) < 0))
    (hN : ∀ k ∈ C.feasible, k ∉ B → k = l ∨ Spares C l k) :
    C.Justified l ↔ ∀ k ∈ C.feasible, k ∈ B → ¬ PaidByClass C l k := by
  constructor
  · exact fun hj k hk _ hp => hj.2 k hk hp.superior
  · refine fun hall => ⟨hl, fun k hk hs => ?_⟩
    by_cases hkB : k ∈ B
    · rcases hB k hk hkB with hp | ⟨ho, hneg⟩
      · exact hall k hk hkB hp
      · exact not_superior_of_net_neg ho hneg hs
    · rcases hN k hk hkB with rfl | h
      · exact superior_irrefl _ hs
      · exact h.not_superior hs

section Numbers

open SmallTable BareCourtTax

theorem one_spares (c : ℝ) : Spares (mk (layers c)) (1 : Fin 3) (0 : Fin 3) := by
  classical
  have prc : ∀ A : Fin 3 → Prop, pr (mk (layers c)) A = (if A 0 then 1 else 0) + (if A 1 then 1 else 0) + if A 2 then 1 else 0 := fun A => by
    show ∑ s : Fin 3, (1 : ℝ) * _ = _
    rw [Fin.sum_univ_three]; simp only [one_mul]
  refine ⟨({2} : Finset (Fin 5)), fun _ => 10, fun _ => 4, fun _ (s : Fin 3) => s = 0 ∨ s = 1, fun _ (s : Fin 3) => s = 0, fun _ _ => by norm_num, fun b hb s => ?_,
    fun b hb s => ?_, fun b _ => ?_, (2 : Fin 5), Finset.mem_singleton_self _, ?_, 19, by norm_num, fun s x hx hlt => ?_⟩
  · rw [Finset.mem_singleton.1 hb]
    show layers c 0 s 2 = _
    rw [(party c s).1]; split_ifs <;> norm_num
  · rw [Finset.mem_singleton.1 hb]
    show layers c 1 s 2 = _
    rw [(party c s).2.1]; split_ifs <;> norm_num
  · rw [prc, prc]; norm_num
  · rw [prc, prc]; norm_num
  · change layers c 1 s x < layers c 0 s x at hlt
    show 19 ≤ layers c 1 s x
    by_cases h3 : x = (3 : Fin 5)
    · rw [h3, (payer c s).2.1]
    · rw [rest c s (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => hx (Finset.mem_singleton.2 h), h3⟩) 1 0] at hlt
      exact absurd hlt (lt_irrefl _)

theorem two_paid {c : ℝ} (h0 : 0 < c) (hc : 3 * c ≤ 4) : PaidByClass (mk (layers c)) (1 : Fin 3) (2 : Fin 3) := by
  have h9 : c ≤ 9 := by linarith
  refine ⟨({2, 3} : Finset (Fin 5)), fun _ => 6, fun _ => 10, fun _ => 0, fun _ _ => 0, fun _ _ => 0, decided, decided, fun s x hx => (rest c s hx 1 2).le,
    layers_within h0 h9 0, fun n => ?_, Or.inr (layers_low h9)⟩
  rw [layers_paid, layers_spared]; split_ifs <;> linarith

theorem two_dear {c : ℝ} (hc : 4 < 3 * c) :
    net (mk (layers c)) ({2, 3} : Finset (Fin 5)) ((mk (layers c)).welfare (2 : Fin 3)) ((mk (layers c)).welfare (1 : Fin 3)) < 0 := by
  unfold net
  refine lt_of_eq_of_lt (two_three fun s b => (1 : ℝ) * 1 * (layers c 2 s b - layers c 1 s b)) ?_
  simp only [(party c _).2.1, (party c _).2.2.1, (payer c _).2.1, (payer c _).2.2.1]
  norm_num
  linarith

theorem numbers_menu {c : ℝ} (h0 : 0 < c) : (mk (layers c)).Justified (1 : Fin 3) ↔ 4 < 3 * c := by
  rw [menu_by_class (C := mk (layers c)) (l := (1 : Fin 3)) trivial (B := {k | k = (2 : Fin 3)}) (S := fun _ => ({2, 3} : Finset (Fin 5))) (fun k _ hk => ?_) fun k _ hk => ?_]
  · refine ⟨fun h => not_le.1 fun hle => h 2 trivial rfl (two_paid h0 hle), fun h k _ hk hp => ?_⟩
    obtain rfl : k = (2 : Fin 3) := hk
    exact not_superior_of_net_neg (fun s x hx => rest c s hx 2 1) (two_dear h) hp.superior
  · obtain rfl : k = (2 : Fin 3) := hk
    rcases le_or_gt (3 * c) 4 with h | h
    · exact Or.inl (two_paid h0 h)
    · exact Or.inr ⟨fun s x hx => rest c s hx 2 1, two_dear h⟩
  · have three : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases three k with rfl | rfl | rfl
    · exact Or.inr (one_spares c)
    · exact Or.inl rfl
    · exact absurd rfl hk

end Numbers

end Lex.BareCourtTaxMenu

#print axioms Lex.BareCourtTaxMenu.menu_by_class
#print axioms Lex.BareCourtTaxMenu.numbers_menu
