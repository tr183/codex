import Lex.Defences

open Finset

namespace Lex.CounterCriminal

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff fin3_succ_ne)
open Contract (PairShift superior_asymm not_superior_of_lt)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

theorem force_beyond_harm :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lD : C.Law) (att vic : C.State → Fin 3),
      BadMinority C ∧ (∀ s, att s ≠ vic s) ∧
      (∀ s, C.welfare lD s (att s) = -4 ∧ C.welfare lN s (vic s) = -3) ∧
      C.Superior lN lD ∧ ¬ C.Justified lD ∧ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit Defences.Models.wSD1 (fun _ _ _ => ()) (fun _ _ => True)
  have hP : PairShift C true false (fun s => s.1 + 1) (fun s => s.1) := by
    refine ⟨fun s => fin3_succ_ne s.1, fun _ => rfl, fun s => Or.inr ?_, fun s b h1 h2 => ?_,
      ⟨((0 : Fin 3), ()), Or.inl ?_⟩⟩
    · show Defences.Models.wSD1 true s s.1 ≤ Defences.Models.wSD1 false s (s.1 + 1) ∧
        Defences.Models.wSD1 true s s.1 ≤ Defences.Models.wSD1 false s s.1 ∧
        Defences.Models.wSD1 true s (s.1 + 1) + Defences.Models.wSD1 true s s.1 ≤
          Defences.Models.wSD1 false s (s.1 + 1) + Defences.Models.wSD1 false s s.1
      rcases s with ⟨j, z⟩
      fin_cases j <;> norm_num [Defences.Models.wSD1]
    · show Defences.Models.wSD1 true s b ≤ Defences.Models.wSD1 false s b
      rcases s with ⟨j, z⟩
      fin_cases j <;> fin_cases b <;> simp_all [Defences.Models.wSD1]
    · show Defences.Models.wSD1 true ((0 : Fin 3), ()) (0 + 1) + Defences.Models.wSD1 true ((0 : Fin 3), ()) 0 <
        Defences.Models.wSD1 false ((0 : Fin 3), ()) (0 + 1) + Defences.Models.wSD1 false ((0 : Fin 3), ()) 0
      norm_num [Defences.Models.wSD1]
  have hsup : C.Superior false true := hP.superior
  refine ⟨C, false, true, fun s => s.1, fun s => s.1 + 1, mk3_badMinority _ _ _,
    fun s => (fin3_succ_ne s.1).symm, fun s => ?_, hsup, hP.not_justified (Set.mem_univ _),
    (mk3_justified_iff _ _ _ false).2 (superior_asymm hsup)⟩
  show Defences.Models.wSD1 true s s.1 = -4 ∧ Defences.Models.wSD1 false s (s.1 + 1) = -3
  rcases s with ⟨j, z⟩
  fin_cases j <;> norm_num [Defences.Models.wSD1]

noncomputable def wNU (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = s.1 then (if l then 0 else -3) else if b = s.1 + 1 then (if l then -4 else -2) else 0

theorem necessity_uncompensated :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lBan lPerm : C.Law) (saved owner : C.State → Fin 3),
      BadMinority C ∧ (∀ s, saved s ≠ owner s) ∧
      (∀ s, C.welfare lPerm s (saved s) - C.welfare lBan s (saved s) = 3) ∧
      (∀ s, C.welfare lBan s (owner s) - C.welfare lPerm s (owner s) = 2) ∧
      ¬ C.Superior lPerm lBan ∧ ¬ C.Superior lBan lPerm ∧ C.Justified lBan ∧ C.Justified lPerm := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wNU (fun _ _ _ => ()) (fun _ _ => True)
  have h1 : ¬ C.Superior true false := not_superior_of_lt (chooser_min (-3))
    (Filter.Eventually.of_forall fun T => by
      rw [mk3_value, mk3_value]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      norm_num [wNU, min_def])
  have h2 : ¬ C.Superior false true := not_superior_of_lt chooser_id
    (Filter.Eventually.of_forall fun T => by
      rw [mk3_value, mk3_value]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      norm_num [wNU])
  refine ⟨C, false, true, fun s => s.1, fun s => s.1 + 1, mk3_badMinority _ _ _,
    fun s => (fin3_succ_ne s.1).symm, fun s => ?_, fun s => ?_, h1, h2,
    (mk3_justified_iff _ _ _ false).2 h1, (mk3_justified_iff _ _ _ true).2 h2⟩
  · show wNU true s s.1 - wNU false s s.1 = 3
    rcases s with ⟨j, z⟩
    fin_cases j <;> norm_num [wNU]
  · show wNU false s (s.1 + 1) - wNU true s (s.1 + 1) = 2
    rcases s with ⟨j, z⟩
    fin_cases j <;> norm_num [wNU]

end Lex.CounterCriminal
