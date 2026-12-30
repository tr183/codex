import Lex.BareStopsAll

namespace Lex.BareBodyCheck

open Finset Contract Filter BareAnyTwo BareStops

section General

open Classical

variable {W : World} {C : Contract W} {l l' : C.Law} {B : Bodies C} {K : Control C} {o o' : C.Office}
variable {V Q : Set W.Being} {h : W.Being → ℝ} {m : C.State → W.Being → ℝ}

def Alone (B : Bodies C) (o o' : C.Office) (s : C.State) : Prop := B.Errs o s ∧ ¬ B.Errs o' s

theorem alone_eq (B : Bodies C) (o o' : C.Office) :
    Checks.mass C (Alone B o o') = B.errChance o - Checks.mass C fun s => B.Errs o s ∧ B.Errs o' s := by
  unfold Checks.mass Bodies.errChance Alone
  rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not (C.states.filter (B.Errs o)) (fun s => ¬ B.Errs o' s)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.filter_filter]; exact Finset.sum_congr (by ext s; simp) fun _ _ => rfl
  · rw [Finset.filter_filter]; exact Finset.sum_congr (by ext s; simp) fun _ _ => rfl

theorem check_superior (hS : Stops C l l' (Alone B o o') V Q h m) (hlt : Outweighs C (Alone B o o') V Q h m) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  ⟨rule_superior hS hlt, fun hf => rule_not_justified hf hS hlt⟩

theorem check_superior_of_chances {V Q : Finset W.Being} (hS : Stops C l l' (Alone B o o') V Q h m)
    (hlt : cost C Q m < (B.errChance o - Checks.mass C fun s => B.Errs o s ∧ B.Errs o' s) * BareChecks.harmAt C h V) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  check_superior hS (outweighs_of_finite (by rw [alone_eq]; exact hlt))

theorem office_checked (hj : C.Justified l) (hfacts : (¬ ∃ o', B.Separate K o' o ∧ C.checks l o' o) →
    ∃ l' ∈ C.feasible, ∃ o', B.Separate K o' o ∧ C.checks l' o' o ∧ ∃ (V Q : Set W.Being) (h : W.Being → ℝ) (m : C.State → W.Being → ℝ),
      Stops C l l' (Alone B o o') V Q h m ∧ Outweighs C (Alone B o o') V Q h m) : ∃ o', B.Separate K o' o ∧ C.checks l o' o := by
  by_contra hn
  obtain ⟨l', hf, o', -, -, V, Q, h, m, hS, hlt⟩ := hfacts hn
  exact rule_not_justified hf hS hlt hj

theorem act_checked (hj : C.Justified l) {a : C.Act} (hfacts : (¬ ∃ o o', B.Separate K o o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) →
    ∃ l' ∈ C.feasible, ∃ o o', B.Separate K o o' ∧ o ∈ C.needs l' a ∧ o' ∈ C.needs l' a ∧ ∃ (V Q : Set W.Being) (h : W.Being → ℝ) (m : C.State → W.Being → ℝ),
      Stops C l l' (Alone B o o') V Q h m ∧ Outweighs C (Alone B o o') V Q h m) : ∃ o o', B.Separate K o o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a := by
  by_contra hn
  obtain ⟨l', hf, o, o', -, -, -, V, Q, h, m, hS, hlt⟩ := hfacts hn
  exact rule_not_justified hf hS hlt hj

theorem bodies_checked (hj : C.Justified l)
    (hoffice : ∀ o, (¬ ∃ o', B.Separate K o' o ∧ C.checks l o' o) →
      ∃ l' ∈ C.feasible, ∃ o', B.Separate K o' o ∧ C.checks l' o' o ∧ ∃ (V Q : Set W.Being) (h : W.Being → ℝ) (m : C.State → W.Being → ℝ),
        Stops C l l' (Alone B o o') V Q h m ∧ Outweighs C (Alone B o o') V Q h m)
    (hact : ∀ a, C.coercive a → (¬ ∃ o o', B.Separate K o o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) →
      ∃ l' ∈ C.feasible, ∃ o o', B.Separate K o o' ∧ o ∈ C.needs l' a ∧ o' ∈ C.needs l' a ∧ ∃ (V Q : Set W.Being) (h : W.Being → ℝ) (m : C.State → W.Being → ℝ),
        Stops C l l' (Alone B o o') V Q h m ∧ Outweighs C (Alone B o o') V Q h m) : B.CheckedBodies K l :=
  ⟨fun o => office_checked hj (hoffice o), fun a ha => act_checked hj (hact a ha)⟩

end General

section Numbers

open Lex.Checks.TwoOffices (world kindT)
open GroupLift.Example (badE)

noncomputable def tab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ := if b = 0 then (if l = false ∧ s ≠ 0 then 1 else 10) else if b = 4 then (if l then 18 else 20) else 10

noncomputable abbrev con : Contract world :=
  Assemble.assemble Bool Set.univ
    { State := Fin 3, states := Finset.univ, bad := badE
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindT] at hb }
    (Assemble.Economy.table tab fun _ _ _ h => absurd trivial h)
    (N := { Office := Bool, checks := fun l o o' => l = true ∧ o ≠ o' })

def bod : Bodies con where
  members o := if o then ({0, 4} : Finset (Fin 5)) else {1, 2, 3}
  members_actor _ _ _ := trivial
  quota _ := 2
  quota_pos _ := two_pos
  quota_le o := by cases o <;> decide

theorem errs_first (s : Fin 3) : bod.Errs false s ↔ s ≠ 0 := by
  unfold Bodies.Errs
  have e : (({1, 2, 3} : Finset (Fin 5)).filter (badE s ·)).card = (@Finset.filter _ (con.bad s ·) (fun _ => Classical.propDecidable _) ({1, 2, 3} : Finset (Fin 5))).card :=
    congrArg Finset.card (by ext; simp only [Finset.mem_filter])
  refine (iff_of_eq (congrArg (2 ≤ ·) e.symm) : (2 ≤ (@Finset.filter _ (con.bad s ·) (fun _ => Classical.propDecidable _) ({1, 2, 3} : Finset (Fin 5))).card) ↔ _).trans ?_
  clear e; revert s; decide

theorem errs_second (s : Fin 3) : bod.Errs true s ↔ s = 0 := by
  unfold Bodies.Errs
  have e : (({0, 4} : Finset (Fin 5)).filter (badE s ·)).card = (@Finset.filter _ (con.bad s ·) (fun _ => Classical.propDecidable _) ({0, 4} : Finset (Fin 5))).card :=
    congrArg Finset.card (by ext; simp only [Finset.mem_filter])
  refine (iff_of_eq (congrArg (2 ≤ ·) e.symm) : (2 ≤ (@Finset.filter _ (con.bad s ·) (fun _ => Classical.propDecidable _) ({0, 4} : Finset (Fin 5))).card) ↔ _).trans ?_
  clear e; revert s; decide

example : ¬ con.Justified false := by
  have hE : ∀ s : Fin 3, Alone bod false true s ↔ s ≠ 0 := fun s => by
    unfold Alone
    rw [errs_first, errs_second]; tauto
  refine (check_superior (C := con) (B := bod) (o := false) (o' := true) (l := false) (l' := true) (V := (({0} : Finset (Fin 5)) : Set (Fin 5))) (Q := (({4} : Finset (Fin 5)) : Set (Fin 5)))
    (h := fun _ => 9) (m := fun _ _ => 2) ⟨fun s hs b hb => ?_, fun s b hb => ?_, fun s b hb => ?_, fun s b s' b' hb' h1 h2 => ?_⟩ (outweighs_of_finite ?_)).2 trivial
  · rw [Finset.mem_coe, Finset.mem_singleton] at hb; subst hb
    show tab false s 0 + 9 ≤ tab true s 0
    simp [tab, (hE s).1 hs]; norm_num
  · rw [Finset.mem_coe, Finset.mem_singleton] at hb
    show tab false s b ≤ tab true s b
    unfold tab; split_ifs <;> simp_all <;> norm_num
  · rw [Finset.mem_coe, Finset.mem_singleton] at hb; subst hb
    refine ⟨by norm_num, ?_⟩
    show tab false s 4 ≤ tab true s 4 + 2
    simp [tab]; norm_num
  · rw [Finset.mem_coe, Finset.mem_singleton] at hb'; subst hb'
    change tab false s b < tab true s b at h1
    show tab false s b ≤ tab true s' 4 ∧ tab true s b ≤ tab false s' 4
    have h4 : b ≠ (4 : Fin 5) := fun e => by subst e; simp [tab] at h1; norm_num at h1
    unfold tab; constructor <;> split_ifs <;> simp_all <;> norm_num
  · classical
    unfold cost BareChecks.harmAt Checks.mass
    rw [Finset.sum_singleton]
    have e : (@Finset.filter (Fin 3) (Alone bod false true) (fun _ => Classical.propDecidable _) Finset.univ) = {1, 2} := by
      ext s; rw [Finset.mem_filter, hE]; revert s; decide
    show ∑ s : Fin 3, (1 : ℝ) * ∑ b ∈ ({4} : Finset (Fin 5)), (1 : ℝ) * 2 < (∑ s ∈ @Finset.filter (Fin 3) (Alone bod false true) (fun _ => Classical.propDecidable _) Finset.univ, (1 : ℝ)) * (1 * 9)
    rw [e, Finset.sum_pair (by decide)]; norm_num

end Numbers

end Lex.BareBodyCheck

#print axioms Lex.BareBodyCheck.alone_eq
#print axioms Lex.BareBodyCheck.check_superior
#print axioms Lex.BareBodyCheck.check_superior_of_chances
#print axioms Lex.BareBodyCheck.bodies_checked
