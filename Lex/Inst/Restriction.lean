import Lex.Checks

open Finset

namespace Lex.AIGovernance

variable {W : World} {C : Contract W}

theorem restriction_general_gen {ctrl : W.Being → Prop} (h : ∀ s b, C.bad s b → ctrl b) {x : W.Being}
    (hx : W.actor x) : ctrl x ∧ 0 < Contract.pBad C x := by
  obtain ⟨s, hs⟩ := (C.bad_possible x hx).1
  exact ⟨h s x hs, Contract.pBad_pos hx⟩

end Lex.AIGovernance

namespace Lex.Inst.Restriction

namespace UnequalModel

open Lex.Checks.TwoOffices (world shareT shareT_nonneg kindT checkedT)

def badU (s : Fin 3) (b : Fin 5) : Prop :=
  (b = 0 ∧ s = 0) ∨ (b = 1 ∧ s ≠ 0) ∨ (b = 2 ∧ s = 1) ∨ (b = 3 ∧ s = 2) ∨ (b = 4 ∧ s = 0)

instance (s : Fin 3) (b : Fin 5) : Decidable (badU s b) := by unfold badU; infer_instance

noncomputable abbrev cu : Contract world :=
  Assemble.assemble (Bool × Bool) Set.univ
    { State := Fin 3, states := Finset.univ, bad := badU
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindT] at hb }
    { welfare := fun _ _ b => shareT b + 1 - 0, suffering := fun _ _ _ => 0
      share := fun _ _ b => shareT b, good := fun _ x e => x + e, env := fun _ _ _ _ => 1, use := fun _ _ _ _ => 1
      regen := fun _ x => x + 1, suffering_nonneg := fun _ _ _ => le_rfl
      welfare_eq := fun _ _ _ => rfl, good_mono_share := fun _ _ _ _ h => by simpa using h
      good_mono_env := fun _ _ _ _ h => by simpa using h, regen_mono := fun _ _ _ h => by simpa using h
      share_nonneg := fun _ _ b => shareT_nonneg b
      budget := fun _ _ _ _ g _ => by
        calc ∑ b ∈ g, shareT b ≤ ∑ b, shareT b := Finset.sum_le_univ_sum_of_nonneg shareT_nonneg
          _ = 1 := by simp [shareT] }
    (N := { Office := Fin 2, Act := Fin 2, coercive := fun _ => True
            checks := fun l o' o => o' ≠ o ∧ checkedT l o = true
            needs := fun l a => if checkedT l a = true then Set.univ else {a} })

theorem exemption_leaks_differ : Contract.pBad cu (0 : Fin 5) = 1 ∧ Contract.pBad cu (1 : Fin 5) = 2 := by
  unfold Contract.pBad
  constructor
  · rw [Finset.sum_filter]; simp [badU]
  · rw [Finset.sum_filter, Fin.sum_univ_three]; simp [badU]; norm_num

theorem not_equalBadChance : ¬ cu.EqualBadChance := by
  intro hE
  have h := hE.pBad_eq (x := (0 : Fin 5)) (y := 1) trivial trivial
  rw [exemption_leaks_differ.1, exemption_leaks_differ.2] at h
  norm_num at h

end UnequalModel

end Lex.Inst.Restriction
