import Lex.DueProcess

namespace Lex.SilenceAndOffenses

open Contract DueProcess Finset Classical

variable {W : World} {C : Contract W} {l l' : C.Law} (V : Verdicts C l l')

noncomputable def dI : ℝ := ∑ s ∈ C.states, C.prob s * (if V.off s ∧ V.off' s then 0 else (if V.conv s then 1 else 0) - (if V.conv' s then 1 else 0))

noncomputable def dG : ℝ := ∑ s ∈ C.states, C.prob s * (if V.off s ∧ V.off' s then (if V.conv s then 1 else 0) - (if V.conv' s then 1 else 0) else 0)

noncomputable def dN : ℝ := ∑ s ∈ C.states, C.prob s * ((if ¬ V.off s ∧ V.off' s ∧ ¬ V.conv' s then 1 else 0) - (if V.off s ∧ ¬ V.off' s ∧ ¬ V.conv s then 1 else 0))

theorem dConv_eq : V.dConv = dI V + dG V := by
  unfold Verdicts.dConv dI dG
  rw [← sum_add_distrib]
  exact sum_congr rfl fun s _ => by split_ifs <;> ring

theorem dHarm_eq : V.dHarm = -(dG V + dN V) := by
  unfold Verdicts.dHarm dG dN
  rw [← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases h1 : V.off s <;> by_cases h2 : V.off' s <;> by_cases h3 : V.conv s <;> by_cases h4 : V.conv' s <;> simp [h1, h2, h3, h4]

theorem U_eq : V.U = C.chance V.accused * V.pen * dI V - (C.chance V.victim * V.harm - C.chance V.accused * V.pen) * dG V - C.chance V.victim * V.harm * dN V := by
  unfold Verdicts.U
  rw [dConv_eq, dHarm_eq]; ring

theorem not_with_dG : V.U = C.chance V.accused * V.pen * dI V - (C.chance V.victim * V.harm - C.chance V.accused * V.pen) * (dG V + dN V) - C.chance V.accused * V.pen * dN V := by
  rw [U_eq]; ring

variable {V}

theorem prefers_iff (hS : V.Severe) (h : 0 ≤ dG V + dN V) :
    C.Prefers l' l ↔ (C.chance V.victim * V.harm - C.chance V.accused * V.pen) * dG V + C.chance V.victim * V.harm * dN V ≤ C.chance V.accused * V.pen * dI V := by
  rw [V.prefers_iff_of_severe hS (by rw [dHarm_eq]; linarith), U_eq]
  constructor <;> intro h <;> linarith

theorem superior (hS : V.Severe) (h : 0 ≤ dG V + dN V)
    (hw : (C.chance V.victim * V.harm - C.chance V.accused * V.pen) * dG V + C.chance V.victim * V.harm * dN V < C.chance V.accused * V.pen * dI V) : C.Superior l' l :=
  V.superior_of_severe hS (by rw [dHarm_eq]; linarith) (by rw [U_eq]; linarith)

theorem not_superior
    (hw : C.chance V.accused * V.pen * dI V < (C.chance V.victim * V.harm - C.chance V.accused * V.pen) * dG V + C.chance V.victim * V.harm * dN V) : ¬ C.Superior l' l :=
  V.not_superior_of_U (by rw [U_eq]; linarith)

theorem dN_zero (h : ∀ s, V.off s ↔ V.off' s) : dN V = 0 :=
  sum_eq_zero fun s _ => by rw [ite_eq_right (fun h' => h'.1 ((h s).2 h'.2.1)), ite_eq_right (fun h' => h'.2.1 ((h s).1 h'.1))]; ring

example : (1 : ℝ) * 1 * 5 - (1 * 3 - 1 * 1) * 0 - 1 * 3 * 2 = -1 ∧ (1 : ℝ) * 1 * 5 - (1 * 3 - 1 * 1) * (0 + 2) = 1 := by norm_num

end Lex.SilenceAndOffenses
