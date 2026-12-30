import Lex.BareHarm
import Lex.APCommonFactor
import Lex.Subsidiarity

namespace Lex.BareLevels

open Finset Contract Filter Classical BareAnyTwo

variable {W : World} {C : Contract W} {l l' : C.Law}

variable {I O : Finset W.Being} {h m : ℝ}

theorem up_net (hd : Disjoint O I) (hO : ∀ s, ∀ b ∈ O, C.welfare l' s b = C.welfare l s b + h)
    (hI : ∀ s, ∀ b ∈ I, C.welfare l' s b = C.welfare l s b - m) :
    net C (O ∪ I) (C.welfare l') (C.welfare l) =
      Contract.mass C * (h * ∑ b ∈ O, C.chance b - m * ∑ b ∈ I, C.chance b) := by
  unfold net Contract.mass
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_union hd, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun b hb => ?_) (Finset.sum_congr rfl fun b hb => ?_)
  · show C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b) = _
    rw [hO s b hb]
    ring
  · show C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b) = _
    rw [hI s b hb]
    ring

theorem up_borne (hO : ∀ s, ∀ b ∈ O, C.welfare l' s b = C.welfare l s b + h)
    (hI : ∀ s, ∀ b ∈ I, C.welfare l' s b = C.welfare l s b - m)
    (ho : ∀ s b, b ∉ O ∪ I → C.welfare l' s b = C.welfare l s b) (hh : 0 ≤ h) (hm : 0 ≤ m)
    (hp : ∀ s s', ∀ b ∈ I, ∀ c ∈ O, C.welfare l' s' c ≤ C.welfare l' s b) :
    Borne (C := C) (C.welfare l') (C.welfare l) := by
  intro s b s' b' h1 h2
  have hbO : b ∈ O := by
    by_contra hn
    by_cases hbI : b ∈ I
    · have := hI s b hbI
      linarith
    · have := ho s b fun h => (Finset.mem_union.1 h).elim hn hbI
      linarith
  have hbI : b' ∈ I := by
    by_contra hn
    by_cases hbO : b' ∈ O
    · have := hO s' b' hbO
      linarith
    · have := ho s' b' fun h => (Finset.mem_union.1 h).elim hbO hn
      linarith
  have := hp s' s b' hbI b hbO
  exact ⟨h1.le.trans this, this.trans h2.le⟩

theorem up_prefers_iff (hm' : 0 < Contract.mass C) (hd : Disjoint O I)
    (hO : ∀ s, ∀ b ∈ O, C.welfare l' s b = C.welfare l s b + h)
    (hI : ∀ s, ∀ b ∈ I, C.welfare l' s b = C.welfare l s b - m)
    (ho : ∀ s b, b ∉ O ∪ I → C.welfare l' s b = C.welfare l s b) (hh : 0 ≤ h) (hm : 0 ≤ m)
    (hp : ∀ s s', ∀ b ∈ I, ∀ c ∈ O, C.welfare l' s' c ≤ C.welfare l' s b) :
    C.Prefers l' l ↔ m * ∑ b ∈ I, C.chance b ≤ h * ∑ b ∈ O, C.chance b := by
  rw [prefers_iff_net ho (up_borne hO hI ho hh hm hp), up_net hd hO hI, mul_nonneg_iff_of_pos_left hm', sub_nonneg]

theorem up_superior (hm' : 0 < Contract.mass C) (hd : Disjoint O I)
    (hO : ∀ s, ∀ b ∈ O, C.welfare l' s b = C.welfare l s b + h)
    (hI : ∀ s, ∀ b ∈ I, C.welfare l' s b = C.welfare l s b - m)
    (ho : ∀ s b, b ∉ O ∪ I → C.welfare l' s b = C.welfare l s b) (hh : 0 ≤ h) (hm : 0 ≤ m)
    (hp : ∀ s s', ∀ b ∈ I, ∀ c ∈ O, C.welfare l' s' c ≤ C.welfare l' s b)
    (hlt : m * ∑ b ∈ I, C.chance b < h * ∑ b ∈ O, C.chance b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hs : C.Superior l' l := superior_of_net ho (up_borne hO hI ho hh hm hp) (by
    rw [up_net hd hO hI]
    exact mul_pos hm' (sub_pos.2 hlt))
  exact ⟨hs, fun hf hj => hj.2 l' hf hs⟩

theorem up_not_superior (hm' : 0 < Contract.mass C) (hd : Disjoint O I)
    (hO : ∀ s, ∀ b ∈ O, C.welfare l' s b = C.welfare l s b + h)
    (hI : ∀ s, ∀ b ∈ I, C.welfare l' s b = C.welfare l s b - m)
    (ho : ∀ s b, b ∉ O ∪ I → C.welfare l' s b = C.welfare l s b)
    (hlt : h * ∑ b ∈ O, C.chance b < m * ∑ b ∈ I, C.chance b) : ¬ C.Superior l' l :=
  not_superior_of_net_neg ho (by
    rw [up_net hd hO hI]
    exact mul_neg_of_pos_of_neg hm' (sub_neg.2 hlt))

def Better (C : Contract W) (l : C.Law) : Prop :=
  ∃ l' ∈ C.feasible, ∃ S : Finset W.Being, (∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b) ∧
    Borne (C := C) (C.welfare l') (C.welfare l) ∧ 0 < net C S (C.welfare l') (C.welfare l)

theorem not_better_of_justified (hj : C.Justified l) : ¬ Better C l := by
  rintro ⟨l', hf, S, ho, hb, hn⟩
  exact not_justified_of_net ho hb hn hf hj

theorem reach_of_justified (hj : C.Justified l) {t : C.Task} {G : Set W.Being}
    (hreason : ∀ b ∈ G, b ∉ C.scope (C.assigned l t) → Better C l) : G ⊆ C.scope (C.assigned l t) := fun b hb => by
  by_contra hn
  exact not_better_of_justified hj (hreason b hb hn)

theorem late_of_far {resp d : ℝ} (hfar : resp * Subsidiarity.lightSpeed < d) : resp < d / Subsidiarity.lightSpeed := by
  rw [lt_div_iff₀ (by norm_num [Subsidiarity.lightSpeed])]
  exact hfar

theorem site_of_justified (hj : C.Justified l) {t : C.Task} {seat : C.Level → Place} {site : Place} {late : C.Level → Prop}
    (hfar : ∀ j, seat j ≠ site → late j)
    (hreason : late (C.assigned l t) → ∃ l' ∈ C.feasible, (∀ s b, C.welfare l s b ≤ C.welfare l' s b) ∧
      ∃ s b, C.welfare l s b < C.welfare l' s b) : seat (C.assigned l t) = site := by
  by_contra hn
  obtain ⟨l', hf, h1, h2⟩ := hreason (hfar _ hn)
  exact BareHarm.harm_not_justified h1 h2 hf hj

theorem mars_late {resp d : ℝ} (hd : 5.46e10 ≤ d) (hr : resp ≤ 180) : resp < d / Subsidiarity.lightSpeed := by
  refine late_of_far (lt_of_lt_of_le ?_ hd)
  have h1 : resp * Subsidiarity.lightSpeed ≤ 180 * Subsidiarity.lightSpeed :=
    mul_le_mul_of_nonneg_right hr (by norm_num [Subsidiarity.lightSpeed])
  refine h1.trans_lt ?_
  norm_num [Subsidiarity.lightSpeed]

theorem not_above_of_justified (hj : C.Justified l) {t : C.Task} {j : C.Level}
    (hreason : C.smaller j (C.assigned l t) → ∃ l' ∈ C.feasible, (∀ s b, C.welfare l s b ≤ C.welfare l' s b) ∧
      ∃ s b, C.welfare l s b < C.welfare l' s b) : ¬ C.smaller j (C.assigned l t) := fun h => by
  obtain ⟨l', hf, h1, h2⟩ := hreason h
  exact BareHarm.harm_not_justified h1 h2 hf hj

theorem not_above_of_justified_net (hj : C.Justified l) {t : C.Task} {j : C.Level}
    (hreason : C.smaller j (C.assigned l t) → Better C l) : ¬ C.smaller j (C.assigned l t) := fun h =>
  not_better_of_justified hj (hreason h)

theorem displaced_not_justified {m : C.Law} (hf : l ∈ C.feasible) (h : ∀ s b, C.welfare m s b ≤ C.welfare l s b)
    (hs : ∃ s b, C.welfare m s b < C.welfare l s b) : ¬ C.Justified m :=
  BareHarm.harm_not_justified h hs hf

theorem same_level_same_verdict (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) :
    (C.Justified l ↔ C.Justified l') ∧ ¬ C.Superior l' l ∧ ¬ C.Superior l l' := by
  refine ⟨BareHarm.same_justified_iff hf hf' h, fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨s, b, hb⟩ := (BareHarm.better_superior_iff fun s b => (h s b).ge).1 hs
    exact absurd hb (h s b).le.not_gt
  · obtain ⟨s, b, hb⟩ := (BareHarm.better_superior_iff fun s b => (h s b).le).1 hs
    exact absurd hb (h s b).ge.not_gt

section Averaged

open APCommonFactor

variable {cap : W.Being → Prop} {K : Type*} {κ : W.Being → C.State → K}

theorem superiorF_iff_flat (w w' : C.State → W.Being → ℝ) :
    SuperiorF C cap κ w w' ↔ SuperiorP C (flatF C cap κ w) (flatF C cap κ w') := by
  unfold SuperiorF SuperiorP PrefersF PrefersP
  simp only [valueF_eq_flat]

theorem superiorF_of_net {S : Finset W.Being}
    (ho : ∀ s b, b ∉ S → flatF C cap κ (C.welfare l') s b = flatF C cap κ (C.welfare l) s b)
    (hb : Borne (C := C) (flatF C cap κ (C.welfare l')) (flatF C cap κ (C.welfare l)))
    (h : 0 < net C S (flatF C cap κ (C.welfare l')) (flatF C cap κ (C.welfare l))) : SuperiorFL C cap κ l' l :=
  (superiorF_iff_flat _ _).2 (superiorP_of_net ho hb (Or.inl h))

theorem superiorF_of_better (h : ∀ s b, C.welfare l s b ≤ C.welfare l' s b)
    (hs : ∃ s b, C.welfare l s b < C.welfare l' s b) : SuperiorFL C cap κ l' l := superiorF_of_pareto h hs

theorem justifiedF_reach (hj : JustifiedF C cap κ l) {t : C.Task} {G : Set W.Being}
    (hreason : ∀ b ∈ G, b ∉ C.scope (C.assigned l t) → ∃ l' ∈ C.feasible, ∃ S : Finset W.Being,
      (∀ s b, b ∉ S → flatF C cap κ (C.welfare l') s b = flatF C cap κ (C.welfare l) s b) ∧
      Borne (C := C) (flatF C cap κ (C.welfare l')) (flatF C cap κ (C.welfare l)) ∧
      0 < net C S (flatF C cap κ (C.welfare l')) (flatF C cap κ (C.welfare l))) :
    G ⊆ C.scope (C.assigned l t) := fun b hb => by
  by_contra hn
  obtain ⟨l', hf, S, ho, hB, hpos⟩ := hreason b hb hn
  exact hj.2 l' hf (superiorF_of_net ho hB hpos)

theorem justifiedF_right_level (hj : JustifiedF C cap κ l) {t : C.Task} {wrong : C.Level → Prop}
    (hreason : wrong (C.assigned l t) → ∃ l' ∈ C.feasible, (∀ s b, C.welfare l s b ≤ C.welfare l' s b) ∧
      ∃ s b, C.welfare l s b < C.welfare l' s b) : ¬ wrong (C.assigned l t) := fun h => by
  obtain ⟨l', hf, h1, h2⟩ := hreason h
  exact hj.2 l' hf (superiorF_of_better h1 h2)

end Averaged

section Example

open SmallTable
open Checks.TwoOffices (world)

noncomputable def tab (l : Fin 2) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b.val < 2 then (if l = 0 then 10 else 8) else (if l = 0 then 4 else 7)

example : (mk tab).Superior (1 : Fin 2) (0 : Fin 2) ∧ ¬ (mk tab).Justified (0 : Fin 2) := by
  have hsum : ∀ A : Finset (Fin 5), ∑ b ∈ A, (mk tab).chance b = A.card := fun A => by
    show ∑ _b ∈ A, (1 : ℝ) = A.card
    simp
  have hms : (0 : ℝ) < Contract.mass (mk tab) := by
    show (0 : ℝ) < ∑ _s : Fin 3, (1 : ℝ)
    norm_num
  have := up_superior (C := mk tab) (l := (0 : Fin 2)) (l' := (1 : Fin 2)) (O := ({2, 3, 4} : Finset (Fin 5)))
    (I := ({0, 1} : Finset (Fin 5))) (h := 3) (m := 2) hms (by decide) (fun s b hb => ?_) (fun s b hb => ?_)
    (fun s b hb => ?_) (by norm_num) (by norm_num) (fun s s' b hb c hc => ?_) (by
      rw [hsum, hsum]
      have e1 : ({2, 3, 4} : Finset (Fin 5)).card = 3 := by decide
      have e2 : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
      rw [e1, e2]
      norm_num)
  · exact ⟨this.1, this.2 trivial⟩
  · show tab 1 s b = tab 0 s b + 3
    fin_cases b <;> simp_all [tab] <;> norm_num
  · show tab 1 s b = tab 0 s b - 2
    fin_cases b <;> simp_all [tab] <;> norm_num
  · exfalso
    fin_cases b <;> simp_all
  · show tab 1 s' c ≤ tab 1 s b
    fin_cases b <;> fin_cases c <;> simp_all [tab] <;> norm_num

end Example

end Lex.BareLevels
