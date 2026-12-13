/-
Lex.CounterCriminal: counterexamples to the reach of two articles of Chapter 4.
Each model satisfies the premises the article's text names and breaks the rule as stated; the
article's own theorem carries a further premise that the text leaves out.

(1) Article R25(1) grants force "to the extent of the least force sufficient to stop the attack". Its theorem
(`Defences.defence_superior`, premise `Contract.PairShift`) needs also that the force costs the attacker no more than
it spares the victim. Model `force_beyond_harm`: the least sufficient force costs the attacker 4 and averts a harm of
3. Forbidding that force is superior for every chooser, and the law of R25(1) is not justified. (Lex.Defences'
`Models.least_force_needed` shows only that allowing defence is not superior; here the rule is rejected outright.)

(2) Article R27(1) makes the use of another's goods to escape a greater harm lawful, unconditionally; (2) orders
compensation. Its theorem (`Defences.LesserEvil.superior`) is a Pareto comparison: the owner must end no worse off,
that is, compensation must actually be paid. Model `necessity_uncompensated`: the harm escaped (3) exceeds the goods'
worth (2), but the being saved does not compensate (it cannot pay) and the owner starts worse off. The utilitarian
prefers the permission, the cautious chooser `min (·) (-3)` the prohibition: neither law is superior and both are
justified. R27(1) is then not derived for every chooser.

Every model is `Worlds.mk3` (three persons of any kind but animals, G3).
-/
import Lex.Defences

open Finset

namespace Lex.CounterCriminal

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff fin3_succ_ne)
open Contract (PairShift superior_asymm not_superior_of_lt)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-! ## 1. Article R25(1): the least sufficient force may exceed the harm it averts -/

/-- **R25(1) as written is not justified where the least sufficient force exceeds the harm** (model SD1 of
Lex.Defences: person `j` attacks `j + 1`; the attack costs the victim 3; the only force that stops it costs the
attacker 4). Every clause of the article holds: the force is the least that stops the attack, and it is used only
against an attacker. Yet forbidding it is superior for every chooser (the pair of attacker and victim loses 3 instead
of 4, and the worse off of the two ends at -3 instead of -4), so the law of R25(1) is not justified and the
prohibition is. -/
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

/-! ## 2. Article R27(1): necessity without compensation actually paid -/

/-- Model NU: in the state `(j, ())` person `j` faces a harm of 3 that it can escape only by destroying goods worth 2
of person `j + 1`, who starts poorer (at -2; the being saved starts at 0). Under the prohibition (`false`) the being
saved bears the harm. Under the permission (`true`) the owner loses the goods and the being saved, unable to pay, does
not compensate. The third person is untouched. -/
noncomputable def wNU (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = s.1 then (if l then 0 else -3) else if b = s.1 + 1 then (if l then -4 else -2) else 0

/-- **R27(1) is not derived for every chooser where compensation is not paid** (model NU). The harm escaped (3)
exceeds the goods' worth (2) and could not otherwise be averted, as R27(1) requires. The utilitarian strictly prefers
the permission (a loss of 4 against 5 per state); the chooser `min (·) (-3)`, which weighs only losses below -3,
strictly prefers the prohibition (the owner would fall to -4). Neither law is superior, and both are justified. -/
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
