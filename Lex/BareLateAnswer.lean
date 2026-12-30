import Lex.BareRemedy
import Lex.BareAtLeast

namespace Lex.BareLateAnswer

open Finset Contract Filter BareAnyTwo BareEnds BareAtLeast

variable {W : World} {C : Contract W} {G J : Finset W.Being} {l l' : C.Law}

open Classical in

theorem unanswered_rejected {late err : C.State → Prop} {m c D D' : ℝ} {q : C.State → W.Being → ℝ} (hd : Disjoint G J)
    (ho : ∀ s b, b ∉ G → b ∉ J → C.welfare l s b ≤ C.welfare l' s b) (hc : 0 ≤ c) (hD' : 0 ≤ D') (hcD : c ≤ D) (hDD : D' ≤ D)
    (hv : ∀ s, ∀ b ∈ G, C.welfare l s b ≤ m - if late s then D else 0) (hu : ∀ s, ∀ b ∈ G, (m - if err s then D' else c) ≤ C.welfare l' s b)
    (hq : ∀ s, ∀ j ∈ J, 0 ≤ q s j) (hJ : ∀ s, ∀ j ∈ J, C.welfare l s j - q s j ≤ C.welfare l' s j)
    (before : ∀ s, ∀ j ∈ J, 0 < q s j → m ≤ C.welfare l s j) (after : ∀ s, ∀ j ∈ J, 0 < q s j → m - D ≤ C.welfare l s j - q s j)
    (h : (∑ b ∈ G, C.chance b) * ((Contract.mass C - chanceOf C err) * c + chanceOf C err * D') +
        ∑ j ∈ J, C.chance j * ∑ s ∈ C.states, C.prob s * q s j < (∑ b ∈ G, C.chance b) * (chanceOf C late * D)) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  let v : C.State → W.Being → ℝ := fun s b => if b ∈ G then m - (if late s then D else 0) else C.welfare l s b
  let u : C.State → W.Being → ℝ := fun s b => if b ∈ G then m - (if err s then D' else c) else if b ∈ J then C.welfare l s b - q s b else C.welfare l s b
  have hJG : ∀ j ∈ J, j ∉ G := fun j hj hg => Finset.disjoint_left.1 hd hg hj
  have hs : SuperiorP C u v := BareRemedy.remedy_superior (E := late) (E' := err) hd
    (fun s b h1 h2 => by simp only [u, v]; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1]) hc hD' hcD hDD
    (fun s b hb => by simp only [v]; rw [ite_eq_left hb]) (fun s b hb => by simp only [u]; rw [ite_eq_left hb]) hq
    (fun s j hj => by simp only [u, v]; rw [ite_eq_right (hJG j hj), ite_eq_left hj, ite_eq_right (hJG j hj)])
    (fun s j hj h1 => by simp only [v]; rw [ite_eq_right (hJG j hj)]; exact before s j hj h1)
    (fun s j hj h1 => by simp only [v]; rw [ite_eq_right (hJG j hj)]; exact after s j hj h1) h
  have hS : C.Superior l' l := superiorP_mono (C := C) hs
    (fun s b => by
      simp only [u]
      by_cases h1 : b ∈ G
      · rw [ite_eq_left h1]; exact hu s b h1
      · rw [ite_eq_right h1]
        by_cases h2 : b ∈ J
        · rw [ite_eq_left h2]; exact hJ s b h2
        · rw [ite_eq_right h2]; exact ho s b h1 h2)
    (fun s b => by
      simp only [v]
      by_cases h1 : b ∈ G
      · rw [ite_eq_left h1]; exact hv s b h1
      · rw [ite_eq_right h1])
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem seat_at_site (V : Levels C) {site : Place} {t : C.Task} (hj : C.Justified l)
    (hlate : V.seat (C.assigned l t) ≠ site → ∃ l' ∈ C.feasible, C.Superior l' l) : V.seat (C.assigned l t) = site := by
  by_contra hne
  obtain ⟨l', hf, hs⟩ := hlate hne
  exact hj.2 l' hf hs

open SmallTable

noncomputable def desk (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 3 then (if l then ![4, 4, 5] s else ![0, 5, 5] s) else if b = 4 then (if l then 9 - 1 / 3 else 9) else 7

theorem numbers : (mk desk).Superior true false := by
  classical
  have h1 : chanceOf (mk desk) (fun s => s = (0 : Fin 3)) = 1 := by
    have hp : ∀ s, (mk desk).prob s = 1 := fun _ => rfl
    unfold chanceOf
    simp only [hp]
    rw [Finset.sum_filter]
    refine (Fin.sum_univ_three _).trans ?_
    norm_num
  have h0 : chanceOf (mk desk) (fun _ => False) = 0 := by
    unfold chanceOf
    simp
  have hm : Contract.mass (mk desk) = 3 := by
    show ∑ _s : Fin 3, (1 : ℝ) = 3
    norm_num
  refine (unanswered_rejected (C := mk desk) (G := ({3} : Finset (Fin 5))) (J := ({4} : Finset (Fin 5))) (late := fun s => s = (0 : Fin 3)) (err := fun _ => False) (m := 5) (c := 1)
    (D := 5) (D' := 5) (q := fun _ _ => 1 / 3) (by decide) (fun s b h3 h4 => ?_) (by norm_num) (by norm_num) (by norm_num) le_rfl (fun s b hb => ?_) (fun s b hb => ?_)
    (fun _ _ _ => by norm_num) (fun s b hb => ?_) (fun s b hb _ => ?_) (fun s b hb _ => ?_) ?_).1
  · have e3 : b ≠ (3 : Fin 5) := fun e => h3 (by simp [e])
    have e4 : b ≠ (4 : Fin 5) := fun e => h4 (by simp [e])
    show desk false s b ≤ desk true s b
    simp [desk, e3, e4]
  · obtain rfl : b = (3 : Fin 5) := Finset.mem_singleton.1 hb
    show desk false s 3 ≤ _
    change Fin 3 at s
    fin_cases s
    · norm_num [desk, Matrix.cons_val]
    · norm_num [desk, Matrix.cons_val]
    · rw [ite_eq_right (show ¬ ((⟨2, by decide⟩ : Fin 3) = 0) by decide)]
      norm_num [desk, Matrix.cons_val]
  · obtain rfl : b = (3 : Fin 5) := Finset.mem_singleton.1 hb
    show _ ≤ desk true s 3
    change Fin 3 at s
    fin_cases s <;> norm_num [desk, Matrix.cons_val]
  · obtain rfl : b = (4 : Fin 5) := Finset.mem_singleton.1 hb
    show desk false s 4 - 1 / 3 ≤ desk true s 4
    norm_num [desk]
  · obtain rfl : b = (4 : Fin 5) := Finset.mem_singleton.1 hb
    show (5 : ℝ) ≤ desk false s 4
    norm_num [desk]
  · obtain rfl : b = (4 : Fin 5) := Finset.mem_singleton.1 hb
    show (5 : ℝ) - 5 ≤ desk false s 4 - 1 / 3
    norm_num [desk]
  · rw [h1, h0, hm, Finset.sum_singleton, Finset.sum_singleton]
    show (1 : ℝ) * ((3 - 0) * 1 + 0 * 5) + 1 * ∑ s : Fin 3, (1 : ℝ) * (1 / 3) < 1 * (1 * 5)
    norm_num

end Lex.BareLateAnswer

#print axioms Lex.BareLateAnswer.unanswered_rejected
#print axioms Lex.BareLateAnswer.seat_at_site
#print axioms Lex.BareLateAnswer.numbers
