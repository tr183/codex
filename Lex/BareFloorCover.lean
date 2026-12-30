import Lex.BareTorts
import Lex.BareAtLeast

namespace Lex.BareFloorCover

open Finset Contract BareAtLeast BareExchange BareTorts

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {M : W.Being → ℝ}

open Classical in

noncomputable def floors (C : Contract W) (G : Finset W.Being) (l' : C.Law) (M : W.Being → ℝ) (s : C.State) (b : W.Being) : ℝ :=
  if b ∈ G then M b else C.welfare l' s b

theorem floors_in {s : C.State} {b : W.Being} (hb : b ∈ G) : floors C G l' M s b = M b := by unfold floors; rw [ite_eq_left hb]

theorem floors_out {s : C.State} {b : W.Being} (hb : b ∉ G) : floors C G l' M s b = C.welfare l' s b := by unfold floors; rw [ite_eq_right hb]

theorem floors_le (hI : ∀ s, ∀ b ∈ G, M b ≤ C.welfare l' s b) (s : C.State) (b : W.Being) : floors C G l' M s b ≤ C.welfare l' s b := by
  by_cases hb : b ∈ G
  · rw [floors_in hb]; exact hI s b hb
  · rw [floors_out hb]

noncomputable abbrev atFloor (C : Contract W) (G : Finset W.Being) (l' l : C.Law) (M : W.Being → ℝ) : Contract W :=
  pair C l' l (floors C G l' M) (C.welfare l)

theorem of_floors (hI : ∀ s, ∀ b ∈ G, M b ≤ C.welfare l' s b) (h : (atFloor C G l' l M).Superior (true : Bool) (false : Bool)) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hs : C.Superior l' l := superiorP_mono (pair_superior.1 h) (floors_le hI) fun _ _ => le_rfl
  exact ⟨hs, fun hf => not_justified_of_superior hf hs⟩

theorem out (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (s : C.State) (b : W.Being) (hb : b ∉ G) :
    C.welfare l s b ≤ floors C G l' M s b := (hout s b hb).trans (floors_out hb).ge

theorem floor_prefers (hI : ∀ s, ∀ b ∈ G, M b ≤ C.welfare l' s b) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hx : ∀ a ∈ G, ∀ b ∈ G, mean C l a < M a → M b < mean C l b → mean C l a ≤ M b ∧ M a ≤ mean C l b)
    (hm : ∑ b ∈ G, C.chance b * mean C l b ≤ ∑ b ∈ G, C.chance b * M b) : C.Prefers l' l :=
  prefersP_mono (pair_prefers.1 (insured_prefers (C := atFloor C G l' l M) (l' := (true : Bool)) (l := (false : Bool)) (M := M)
    (fun _ _ hb => floors_in hb) (out hout) hx hm)) (floors_le hI) fun _ _ => le_rfl

theorem floor_superior (hst : C.states.Nonempty) (hI : ∀ s, ∀ b ∈ G, M b ≤ C.welfare l' s b)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hx : ∀ a ∈ G, ∀ b ∈ G, mean C l a < M a → M b < mean C l b → mean C l a ≤ M b ∧ M a ≤ mean C l b)
    (hm : ∑ b ∈ G, C.chance b * mean C l b ≤ ∑ b ∈ G, C.chance b * M b)
    (hs : ∑ b ∈ G, C.chance b * mean C l b < ∑ b ∈ G, C.chance b * M b ∨ (∃ s, ∃ b ∈ G, C.welfare l s b ≠ mean C l b) ∨
      ∃ a ∈ G, mean C l a < M a ∧ ∀ b ∈ G, M b < mean C l b → mean C l a < M b) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  of_floors hI (insured_superior (C := atFloor C G l' l M) (l' := (true : Bool)) (l := (false : Bool)) (M := M) hst
    (fun _ _ hb => floors_in hb) (out hout) hx hm hs).1

theorem floor_dearer {base : W.Being → ℝ} {k : C.State → ℝ} {k' : ℝ} (hG : G.Nonempty) (hI : ∀ s, ∀ b ∈ G, base b - k' ≤ C.welfare l' s b)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hT : ∑ b ∈ G, C.chance b * C.expWelfare l b ≤ ∑ b ∈ G, C.chance b * ∑ s ∈ C.states, C.prob s * (base b - k s))
    (hk : ∑ s ∈ C.states, C.prob s * k' < ∑ s ∈ C.states, C.prob s * k s) (ho : Ordered C G l fun b => base b - k') :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  of_floors (M := fun b => base b - k') hI (dearer_superior (C := atFloor C G l' l fun b => base b - k') (l' := (true : Bool)) (l := (false : Bool)) hG
    (fun _ _ hb => floors_in (M := fun b => base b - k') hb) (out hout) hT hk ho).1

theorem floor_cheaper_care {A : Type*} {cost : A → ℝ} {x : C.State → A} {xs : A} (hs : Minimizes cost xs) {s0 : C.State} (hne : ¬ Minimizes cost (x s0))
    {base : W.Being → ℝ} (hG : G.Nonempty)
    (hT : ∑ b ∈ G, C.chance b * C.expWelfare l b ≤ ∑ b ∈ G, C.chance b * ∑ s ∈ C.states, C.prob s * (base b - cost (x s)))
    (hI : ∀ s, ∀ b ∈ G, base b - cost xs ≤ C.welfare l' s b) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (ho : Ordered C G l fun b => base b - cost xs) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  of_floors (M := fun b => base b - cost xs) hI (cheaper_care_superior (C := atFloor C G l' l fun b => base b - cost xs) (l' := (true : Bool))
    (l := (false : Bool)) hs hne hG hT (fun _ _ hb => floors_in (M := fun b => base b - cost xs) hb) (out hout) ho).1

theorem floor_careless {X : Type*} {cost priv : X → ℝ} {i : W.Being} (hi : W.actor i) {care : C.Action → X}
    (hcare : Function.Surjective care) {r : C.State → ℝ} (hpay : ∀ s a, C.payoffIf l s i a = r s - priv (care a))
    (hbad : ∀ x, Minimizes priv x → ¬ Minimizes cost x) {xs : X} (hs : Minimizes cost xs) {base : W.Being → ℝ} (hG : G.Nonempty)
    (hT : ∑ b ∈ G, C.chance b * C.expWelfare l b ≤ ∑ b ∈ G, C.chance b * ∑ s ∈ C.states, C.prob s * (base b - cost (care (C.act l s i))))
    (hI : ∀ s, ∀ b ∈ G, base b - cost xs ≤ C.welfare l' s b) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (ho : Ordered C G l fun b => base b - cost xs) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have h : ∀ (s : C.State) (a : C.Action), C.payoffIf l s i a + (C.welfare l s i - C.welfare l s i) = r s - priv (care a) := fun s a => by
    rw [sub_self, add_zero, hpay]
  exact of_floors (M := fun b => base b - cost xs) hI (careless_rule_not_justified (C := atFloor C G l' l fun b => base b - cost xs) (l' := (true : Bool))
    (l := (false : Bool)) hi hcare (r := r) h hbad hs hG hT (fun _ _ hb => floors_in (M := fun b => base b - cost xs) hb) (out hout) ho).1

theorem floor_activity {u : ℝ → ℝ} {a b sN sE uN uE : ℝ} (hab : a < b) (hsE : 0 < sE) (hsN : 0 ≤ sN) (huE : HasDerivAt u uE sE)
    (huN : HasDerivAt u uN sN) (hN : ∀ s, 0 ≤ s → u s - s * a ≤ u sN - sN * a) (hE : ∀ s, 0 ≤ s → u s - s * b ≤ u sE - sE * b)
    {base : W.Being → ℝ} (hG : G.Nonempty) (hst : C.states.Nonempty)
    (hT : ∑ x ∈ G, C.chance x * C.expWelfare l x ≤ ∑ x ∈ G, C.chance x * ∑ s ∈ C.states, C.prob s * (base x - -(u sN - sN * b)))
    (hI : ∀ s, ∀ x ∈ G, base x - -(u sE - sE * b) ≤ C.welfare l' s x) (hout : ∀ s x, x ∉ G → C.welfare l s x ≤ C.welfare l' s x)
    (ho : Ordered C G l fun x => base x - -(u sE - sE * b)) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  of_floors (M := fun x => base x - -(u sE - sE * b)) hI (activity_superior (C := atFloor C G l' l fun x => base x - -(u sE - sE * b))
    (l' := (true : Bool)) (l := (false : Bool)) hab hsE hsN huE huN hN hE hG hst hT (fun _ _ hb => floors_in (M := fun x => base x - -(u sE - sE * b)) hb)
    (out hout) ho).1

theorem floor_uninsured (hI : ∀ s, ∀ b ∈ G, M b ≤ C.welfare l' s b) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (ho : Ordered C G l M) (hm : ∑ b ∈ G, C.chance b * mean C l b ≤ ∑ b ∈ G, C.chance b * M b) {s s' : C.State} {b : W.Being} (hb : b ∈ G)
    (hvar : C.welfare l s b ≠ C.welfare l s' b) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  of_floors hI (uninsured_superior (C := atFloor C G l' l M) (l' := (true : Bool)) (l := (false : Bool)) (M := M)
    (fun _ _ hb => floors_in hb) (out hout) ho hm (s := s) (s' := s') hb hvar).1

theorem of_floors_avg {cap : W.Being → Prop} (hI : ∀ s, ∀ b ∈ G, M b ≤ C.welfare l' s b)
    (h : (atFloor C G l' l M).SuperiorAPG cap (true : Bool) (false : Bool)) :
    C.SuperiorAPG cap l' l ∧ (l' ∈ C.feasible → ¬ C.JustifiedAPG cap l) := by
  have hs : C.SuperiorAPG cap l' l := superiorAPG_iff.2 (superiorP_mono (pair_superiorAPG.1 h) (apgProfile_mono cap (floors_le hI))
    (apgProfile_mono cap fun _ _ => le_rfl))
  exact ⟨hs, fun hf hj => hj.2 l' hf hs⟩

open SmallTable

noncomputable def cover7 (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if l then (if b = 3 then ![7, 7, 8] s else if b = 4 then ![7, 9, 7] s else 0) else (if b = 3 then ![3, 9, 9] s else if b = 4 then ![9, 3, 9] s else 0)

theorem mean7 (b : Fin 5) (hb : b = 3 ∨ b = 4) : mean (mk cover7) false b = 7 := by
  have hm : Contract.mass (mk cover7) = 3 := by
    show ∑ _s : Fin 3, (1 : ℝ) = 3
    norm_num
  have he : (mk cover7).expWelfare false b = 21 := by
    show ∑ s : Fin 3, (1 : ℝ) * cover7 false s b = 21
    rcases hb with rfl | rfl <;> norm_num [cover7, Fin.sum_univ_three, Matrix.cons_val]
  unfold mean
  rw [hm, he]; norm_num

theorem numbers : (mk cover7).Superior true false := by
  have hG : ∀ b ∈ ({3, 4} : Finset (Fin 5)), b = 3 ∨ b = 4 := fun b hb => by simpa using hb
  refine (floor_uninsured (C := mk cover7) (G := ({3, 4} : Finset (Fin 5))) (l' := true) (l := false) (M := fun _ => 7) (fun s b hb => ?_) (fun s b hb => ?_)
    (fun a ha b hb h => absurd h (by rw [mean7 a (hG a ha)]; exact lt_irrefl _)) ?_ (s := (0 : Fin 3)) (s' := (1 : Fin 3)) (b := (3 : Fin 5)) (by simp) ?_).1
  · show (7 : ℝ) ≤ cover7 true s b
    rcases hG b hb with rfl | rfl <;> fin_cases s <;> norm_num [cover7, Matrix.cons_val]
  · have h3 : b ≠ (3 : Fin 5) := fun e => hb (by simp [e])
    have h4 : b ≠ (4 : Fin 5) := fun e => hb (by simp [e])
    show cover7 false s b ≤ cover7 true s b
    simp [cover7, h3, h4]
  · exact Finset.sum_le_sum fun b hb => by rw [mean7 b (hG b hb)]
  · show cover7 false 0 3 ≠ cover7 false 1 3
    norm_num [cover7, Matrix.cons_val]

end Lex.BareFloorCover

#print axioms Lex.BareFloorCover.floor_prefers
#print axioms Lex.BareFloorCover.floor_superior
#print axioms Lex.BareFloorCover.floor_dearer
#print axioms Lex.BareFloorCover.floor_cheaper_care
#print axioms Lex.BareFloorCover.floor_careless
#print axioms Lex.BareFloorCover.floor_activity
#print axioms Lex.BareFloorCover.floor_uninsured
#print axioms Lex.BareFloorCover.of_floors_avg
#print axioms Lex.BareFloorCover.numbers
