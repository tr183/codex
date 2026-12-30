import Lex.BareAnySchedule

namespace Lex.BareOneMoreIncome

open Finset Contract FiniteLots BareExchange
open Lex.SmallTable (mk)

section Finite

variable {ι A : Type*} {G : Finset ι} {U : ι → ℝ → A → ℝ} {cost : A → ℝ} {ν : ι → ℝ} {E : ℝ} {c : ι → ℝ} {x : ι → A}

def Likes (G : Finset ι) (U : ι → ℝ → A → ℝ) (c : ι → ℝ) (x : ι → A) : Prop := ∀ a ∈ G, ∀ b ∈ G, U a (c b) (x b) ≤ U a (c a) (x a)

open Classical in

theorem option_added_any (hS : Likes G U c x) (hB : BareAnySchedule.Within G ν cost E c x) {z : A} {k : ℝ}
    (hrev : ∑ b ∈ G with U b (c b) (x b) < U b k z, ν b * (k + cost z) ≤ ∑ b ∈ G with U b (c b) (x b) < U b k z, ν b * (c b + cost (x b))) :
    Likes G U (fun b => if U b (c b) (x b) < U b k z then k else c b) (fun b => if U b (c b) (x b) < U b k z then z else x b) ∧
      BareAnySchedule.Within G ν cost E (fun b => if U b (c b) (x b) < U b k z then k else c b) (fun b => if U b (c b) (x b) < U b k z then z else x b) := by
  constructor
  · intro a ha b hb
    have h1 := hS a ha b hb
    dsimp only
    split_ifs with h2 h3 <;> linarith
  · unfold BareAnySchedule.Within at hB ⊢
    rw [← Finset.sum_filter_add_sum_filter_not G (fun b => U b (c b) (x b) < U b k z)] at hB ⊢
    have e1 : ∑ b ∈ G with U b (c b) (x b) < U b k z, ν b * ((if U b (c b) (x b) < U b k z then k else c b) + cost (if U b (c b) (x b) < U b k z then z else x b)) =
        ∑ b ∈ G with U b (c b) (x b) < U b k z, ν b * (k + cost z) := Finset.sum_congr rfl fun b hb => by
      rw [ite_eq_left (Finset.mem_filter.1 hb).2, ite_eq_left (Finset.mem_filter.1 hb).2]
    have e2 : ∑ b ∈ G with ¬ U b (c b) (x b) < U b k z, ν b * ((if U b (c b) (x b) < U b k z then k else c b) + cost (if U b (c b) (x b) < U b k z then z else x b)) =
        ∑ b ∈ G with ¬ U b (c b) (x b) < U b k z, ν b * (c b + cost (x b)) := Finset.sum_congr rfl fun b hb => by
      rw [ite_eq_right (Finset.mem_filter.1 hb).2, ite_eq_right (Finset.mem_filter.1 hb).2]
    rw [e1, e2]; linarith

end Finite

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {A : Type*} {U : C.State → W.Being → ℝ → A → ℝ} {cost : A → ℝ} {ν : W.Being → ℝ} {E : ℝ}
  {c : C.State → W.Being → ℝ} {x : C.State → W.Being → A}

theorem option_any_wants (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = U s b (c s b) (x s b)) (hS : ∀ s, Likes G (U s) (c s) (x s)) (hB : ∀ s, BareAnySchedule.Within G ν cost E (c s) (x s))
    {z : C.State → A} {k : C.State → ℝ}
    (hrev : ∀ s, ∑ b ∈ G with U s b (c s b) (x s b) < U s b (k s) (z s), ν b * (k s + cost (z s)) ≤
      ∑ b ∈ G with U s b (c s b) (x s b) < U s b (k s) (z s), ν b * (c s b + cost (x s b)))
    (hs : ∃ s, ∃ b ∈ G, U s b (c s b) (x s b) < U s b (k s) (z s)) :
    ∃ (c' : C.State → W.Being → ℝ) (x' : C.State → W.Being → A),
      (∀ s, ∀ b ∈ G, (c' s b = k s ∧ x' s b = z s ∧ U s b (c s b) (x s b) < U s b (k s) (z s)) ∨ (c' s b = c s b ∧ x' s b = x s b ∧ U s b (k s) (z s) ≤ U s b (c s b) (x s b))) ∧
      (∀ s, Likes G (U s) (c' s) (x' s)) ∧ (∀ s, BareAnySchedule.Within G ν cost E (c' s) (x' s)) ∧
      ((∀ s, ∀ b ∈ G, C.welfare l' s b = U s b (c' s b) (x' s b)) → (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) → C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l)) := by
  classical
  refine ⟨fun s b => if U s b (c s b) (x s b) < U s b (k s) (z s) then k s else c s b, fun s b => if U s b (c s b) (x s b) < U s b (k s) (z s) then z s else x s b, fun s b _ => ?_,
    fun s => (option_added_any (hS s) (hB s) (hrev s)).1, fun s => (option_added_any (hS s) (hB s) (hrev s)).2, fun h' hout => BareAnySchedule.nobody_loses hout (fun s b hb => ?_) ?_⟩
  · dsimp only
    split_ifs with h
    · exact Or.inl ⟨rfl, rfl, h⟩
    · exact Or.inr ⟨rfl, rfl, not_lt.1 h⟩
  · rw [hl s b hb, h' s b hb]; dsimp only; split_ifs with h
    · exact h.le
    · exact le_rfl
  · obtain ⟨s, b, hb, h⟩ := hs
    exact ⟨s, b, hb, by rw [hl s b hb, h' s b hb]; dsimp only; rw [ite_eq_left h, ite_eq_left h]; exact h⟩

noncomputable def uN : Fin 5 → ℝ → Fin 3 → ℝ := fun b m i =>
  if b = 2 then min m 3 - (if i = 2 then 2 else if i = 1 then 1 / 2 else 0) else m - (if i = 2 then 9 else if i = 1 then 9 else 0)

noncomputable def cN : Fin 5 → ℝ := fun b => if b = 2 then 4 else 0
def xN : Fin 5 → Fin 3 := fun b => if b = 2 then 2 else 0
noncomputable def incN : Fin 3 → ℝ := fun i => if i = 2 then 4 else if i = 1 then 2 else 0
noncomputable def wO : Bool → Fin 3 → Fin 5 → ℝ := fun l _ b => if b = 2 then (if l then 3 / 2 else 1) else 0

theorem numbers_wants : (mk wO).Superior true false ∧ ¬ (mk wO).Justified false := by
  have e02 : (0 : Fin 5) ≠ 2 := by decide
  have e12 : (1 : Fin 5) ≠ 2 := by decide
  have ht : ∀ b ∈ ({0, 1, 2} : Finset (Fin 5)), uN b (cN b) (xN b) < uN b 2 1 ↔ b = 2 := fun b hb => by
    fin_cases hb <;> norm_num [uN, cN, xN, e02, e12]
  obtain ⟨c', x', h1, -, -, h2⟩ := option_any_wants (C := mk wO) (G := ({0, 1, 2} : Finset (Fin 5))) (l := false) (l' := true) (U := fun _ => uN) (cost := fun i => -incN i) (ν := fun _ => 1) (E := 0)
    (c := fun _ => cN) (x := fun _ => xN) (z := fun _ => 1) (k := fun _ => 2)
    (fun s b hb => by
      show wO false s b = _
      fin_cases hb <;> norm_num [wO, uN, cN, xN, e02, e12])
    (fun s a ha b hb => by
      show uN a (cN b) (xN b) ≤ uN a (cN a) (xN a)
      fin_cases ha <;> fin_cases hb <;> norm_num [uN, cN, xN, e02, e12])
    (fun s => by
      show ∑ b ∈ ({0, 1, 2} : Finset (Fin 5)), (1 : ℝ) * (cN b + -incN (xN b)) + 0 ≤ 0
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [cN, xN, incN, e02, e12])
    (fun s => by
      refine Finset.sum_le_sum fun b hb => ?_
      have hb2 := (ht b (Finset.mem_filter.1 hb).1).1 (Finset.mem_filter.1 hb).2
      subst hb2
      norm_num [cN, xN, incN])
    ⟨(0 : Fin 3), (2 : Fin 5), by decide, (ht 2 (by decide)).2 rfl⟩
  have r := h2 (fun s b hb => by
      rcases h1 s b hb with ⟨e1, e2, h⟩ | ⟨e1, e2, h⟩
      · rw [e1, e2]
        obtain rfl := (ht b hb).1 h
        show wO true s 2 = uN 2 2 1
        norm_num [wO, uN]
      · rw [e1, e2]
        have hb2 : b ≠ 2 := fun e => absurd ((ht b hb).2 e) (not_lt.2 h)
        show wO true s b = uN b (cN b) (xN b)
        fin_cases hb
        · norm_num [wO, uN, cN, xN, e02]
        · norm_num [wO, uN, cN, xN, e12]
        · exact absurd rfl hb2)
    (fun s b hb => by
      show (if b = 2 then (1 : ℝ) else 0) ≤ if b = 2 then 3 / 2 else 0
      split_ifs <;> norm_num)
  exact ⟨r.1, r.2 (Set.mem_univ _)⟩

end Lex.BareOneMoreIncome

#print axioms Lex.BareOneMoreIncome.option_added_any
#print axioms Lex.BareOneMoreIncome.option_any_wants
#print axioms Lex.BareOneMoreIncome.numbers_wants
