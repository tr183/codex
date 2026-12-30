import Lex.HigherMinimum

namespace Lex.HigherLeastAlone

open Finset Contract FiniteLots HigherMinimum

section Alone

variable {W : World} {C : Contract W} {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {s : ℝ → ℝ} {a b : C.Law} {M t : ℝ} {compt : C.State → W.Being → Prop}

theorem alone (L : Laws C a b P w x y s M) {j : ι} (hj : j ∈ P) (hmin : ∀ i ∈ P, x j ≤ x i) (ht : t = min (x j) M) (low : ∃ i ∈ P, y i < M) : OrderOfDecision C id {a, b} compt t = {a} := by
  refine Set.Subset.antisymm (fun l hl => ?_) (Set.singleton_subset_iff.2 (higher_kept L))
  rcases hl.1 with h | h
  · exact h
  · rw [Set.mem_singleton_iff.1 h] at hl
    obtain ⟨i, hi, hlt⟩ := low
    exact absurd (((lower_kept_iff_sustainable L hj hmin ht).1 hl).2 i hi) (not_le.2 hlt)

end Alone

open HigherMinimum.Example
open Checks.TwoOffices (world)

noncomputable def Xm : Bool → Fin 5 → ℝ
  | true => ![4, 27, 40, 50, 50]
  | false => ![7 / 2, 30, 41, 50, 50]

noncomputable abbrev cM : Contract world := SmallTable.mk (tab Xm)

theorem lm : Laws cM true false {0, 1, 2} (fun _ => 3) (Xm true) (Xm false) short 50 := by
  refine laws ⟨0, by decide, fun j hj => ?_⟩ (fun c hc => ?_) ⟨3, by decide⟩
  · fin_cases j <;> first | exact absurd hj (by decide) | norm_num [Xm]
  · fin_cases c <;> simp [Xm] at hc ⊢

theorem minimum_cut : (∀ l, cM.JustifiedWithin Set.univ l) ∧ ∑ i, Xm true i < ∑ i, Xm false i ∧ OrderOfDecision cM id {true, false} (fun _ _ => True) 4 = {true} := by
  have hW : ¬ cM.Superior true false := by
    intro h
    have := ((superior_iff lm.gives).1 h).1.mean
    norm_num [Xm, Finset.sum_insert] at this
  refine ⟨fun l => ⟨Set.mem_univ _, Set.mem_univ _, fun l' _ _ h => ?_⟩, by norm_num [Xm, Fin.sum_univ_five], alone lm (j := 0) (by decide) (fun i hi => ?_) (by norm_num [Xm]) ⟨0, by decide, by norm_num [Xm]⟩⟩
  · cases l <;> cases l'
    · exact superior_irrefl _ h
    · exact hW h
    · exact not_superior lm h
    · exact superior_irrefl _ h
  · fin_cases i <;> first | exact absurd hi (by decide) | norm_num [Xm]

noncomputable def Xr : Bool → Fin 5 → ℝ
  | true => ![5, 8, 50, 50, 50]
  | false => ![2, 12, 50, 50, 50]

noncomputable abbrev cR : Contract world := SmallTable.mk (tab Xr)

theorem lr : Laws cR true false {0, 1} (fun _ => 3) (Xr true) (Xr false) short 50 := by
  refine laws ⟨0, by decide, fun j hj => ?_⟩ (fun c hc => ?_) ⟨3, by decide⟩
  · fin_cases j <;> first | exact absurd hj (by decide) | norm_num [Xr]
  · fin_cases c <;> simp [Xr] at hc ⊢

theorem relief : ¬ cR.Superior false true ∧ ¬ cR.Superior true false ∧ OrderOfDecision cR id {true, false} (fun _ _ => True) 5 = {true} := by
  refine ⟨not_superior lr, fun h => ?_, alone lr (j := 0) (by decide) (fun i hi => ?_) (by norm_num [Xr]) ⟨0, by decide, by norm_num [Xr]⟩⟩
  · have := ((superior_iff lr.gives).1 h).1.mean
    norm_num [Xr, Finset.sum_insert] at this
  · fin_cases i <;> first | exact absurd hi (by decide) | norm_num [Xr]

def lev : Bool → Fin 4 → ℝ
  | true => ![0, -2, 0, -3]
  | false => ![-3, 0, 2, -3]

def pain : Bool → Fin 4 → ℝ
  | true => ![-1, -1, -1, -1]
  | false => ![-1, -1, 0, -1]

def Suffering (l : Bool) : Prop := ∀ l', Sup univ (fun _ => 1) (pain l') (pain l) → Weak univ (fun _ => 1) (lev l) (lev l')

theorem flat_schedule : (¬ Weak univ (fun _ => 1) (lev true) (lev false)) ∧ (¬ Weak univ (fun _ => 1) (lev false) (lev true)) ∧
    MinCascade.undom [Suffering, fun _ => True, fun _ => True, fun l => ∀ i, -3 ≤ lev l i] {true, false} = {false} := by
  have h1 : ¬ Weak univ (fun _ => 1) (lev true) (lev false) := fun h => by
    have := h.mean
    norm_num [lev, Fin.sum_univ_four] at this
  have h2 : ¬ Weak univ (fun _ => 1) (lev false) (lev true) := fun h => by
    have := weak_iff_caps.1 h (-2)
    norm_num [lev, Fin.sum_univ_four, min_def] at this
  have hs : Sup univ (fun _ => 1) (pain false) (pain true) := sup_of_le (fun _ _ => zero_le_one) (fun i _ => by fin_cases i <;> norm_num [pain]) (mem_univ 2) one_pos (by norm_num [pain])
  have pass : Suffering false := fun l' h => by
    cases l'
    · exact absurd h not_sup_self
    · exact absurd h hs.not_symm
  have fail : ¬ Suffering true := fun h => h1 (h false hs)
  have hf : ∀ i, -3 ≤ lev false i := fun i => by fin_cases i <;> norm_num [lev]
  refine ⟨h1, h2, Set.ext fun l => ⟨fun ⟨_, hd⟩ => ?_, ?_⟩⟩
  · cases l
    · rfl
    · refine absurd ⟨fun T hT _ => ?_, _, List.mem_cons_self, pass, fail⟩ (hd false (by simp))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl
      exacts [pass, trivial, trivial, hf]
  · rintro rfl
    refine ⟨by simp, fun l' _ ⟨hall, T, hT, hTl, hnT⟩ => ?_⟩
    cases l'
    · exact hnT hTl
    · exact fail (hall _ List.mem_cons_self pass)

end Lex.HigherLeastAlone
