import Lex.Checks

open Finset

namespace Lex.Inst.Removal

variable {W : World} {C : Contract W}

structure Menu (C : Contract W) where
  remove : C.Law
  keep : C.Law
  holder : W.Being
  D : C.State → Prop
  remove_feasible : remove ∈ C.feasible
  keep_feasible : keep ∈ C.feasible
  only_two : ∀ l ∈ C.feasible, l = remove ∨ l = keep
  same_outside : ∀ s, ¬ D s → ∀ b, C.suffering remove s b = C.suffering keep s b
  spares_bad : ∀ s, D s → C.bad s holder → ∀ b, C.suffering remove s b ≤ C.suffering keep s b
  goods_only : ∀ s, D s → ¬ C.bad s holder → ∀ b, C.suffering remove s b ≤ C.suffering keep s b
  harm_suffering : ∃ s, D s ∧ C.bad s holder ∧ ∃ x, C.suffering remove s x < C.suffering keep s x
  no_consent : ∀ s b, ¬ C.consents keep s b

namespace Menu

variable (M : Menu C)

theorem remove_le : ∀ s b, C.suffering M.remove s b ≤ C.suffering M.keep s b := by
  intro s b
  by_cases hD : M.D s
  · by_cases hb : C.bad s M.holder
    · exact M.spares_bad s hD hb b
    · exact M.goods_only s hD hb b
  · exact (M.same_outside s hD b).le

end Menu

theorem step1_removal (M : Menu C) : Contract.VeiledProtects C M.remove ∧ ¬ Contract.VeiledProtects C M.keep := by
  refine ⟨Contract.veiledProtects_of_le fun l hl s b => ?_, ?_⟩
  · rcases M.only_two l hl with rfl | rfl
    · exact le_rfl
    · exact M.remove_le s b
  · obtain ⟨s, -, -, x, hx⟩ := M.harm_suffering
    exact Contract.not_veiledProtects_of_lt M.remove_feasible M.remove_le hx (M.no_consent s x)

theorem step1_both_of_equal {lR lK : C.Law} (only_two : ∀ l ∈ C.feasible, l = lR ∨ l = lK)
    (h : ∀ s b, C.suffering lR s b = C.suffering lK s b) :
    Contract.VeiledProtects C lR ∧ Contract.VeiledProtects C lK := by
  constructor
  · refine Contract.veiledProtects_of_le fun l hl s b => ?_
    rcases only_two l hl with rfl | rfl
    · exact le_rfl
    · exact (h s b).le
  · refine Contract.veiledProtects_of_le fun l hl s b => ?_
    rcases only_two l hl with rfl | rfl
    · exact (h s b).ge
    · exact le_rfl

namespace Model

open Lex.Checks.TwoOffices (world shareT shareT_nonneg kindT checkedT)

abbrev S := Bool × Bool

def badM (s : S) (b : Fin 5) : Prop :=
  (b = 4 ∧ s.1 = true) ∨ (b = 0 ∧ s.1 = false) ∨ (b = 1 ∧ s.2 = true) ∨ (b = 2 ∧ s.2 = false) ∨
    (b = 3 ∧ s.1 ≠ s.2)

instance (s : S) (b : Fin 5) : Decidable (badM s b) := by unfold badM; infer_instance

noncomputable def sufM (l : Bool) (s : S) (b : Fin 5) : ℝ :=
  if b = 2 ∧ s.1 = true ∧ (s.2 = true → l = false) then 1 else 0

noncomputable def shareM (l : Bool) (s : S) (b : Fin 5) : ℝ :=
  if b = 4 ∧ ¬ (l = true ∧ s.2 = true) then 1 else 0

theorem shareM_nonneg (l : Bool) (s : S) (b : Fin 5) : 0 ≤ shareM l s b := by
  unfold shareM; split_ifs <;> norm_num

theorem shareM_le (l : Bool) (s : S) (b : Fin 5) : shareM l s b ≤ shareT b := by
  unfold shareM shareT; split_ifs <;> simp_all

noncomputable abbrev cr : Contract world :=
  Assemble.assemble Bool Set.univ
    { State := S, states := Finset.univ, bad := badM
      some_bad := fun s => ⟨if s.1 then 4 else 0, by rcases s with ⟨_ | _, _ | _⟩ <;> decide⟩
      some_good := fun s => ⟨if s.1 then 0 else 4, trivial, by rcases s with ⟨_ | _, _ | _⟩ <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindT] at hb }
    { welfare := fun l s b => shareM l s b + 1 - sufM l s b, suffering := sufM
      share := shareM, good := fun _ x e => x + e, env := fun _ _ _ _ => 1, use := fun _ _ _ _ => 1
      regen := fun _ x => x + 1, suffering_nonneg := fun l s b => by unfold sufM; split_ifs <;> norm_num
      welfare_eq := fun _ _ _ => rfl, good_mono_share := fun _ _ _ _ h => by simpa using h
      good_mono_env := fun _ _ _ _ h => by simpa using h, regen_mono := fun _ _ _ h => by simpa using h
      share_nonneg := shareM_nonneg
      budget := fun l s _ _ g _ => by
        calc ∑ b ∈ g, shareM l s b ≤ ∑ b ∈ g, shareT b := Finset.sum_le_sum fun b _ => shareM_le l s b
          _ ≤ ∑ b, shareT b := Finset.sum_le_univ_sum_of_nonneg shareT_nonneg
          _ = 1 := by simp [shareT] }
    (N := { Office := Fin 2, Act := Fin 2, coercive := fun _ => True
            checks := fun l o' o => o' ≠ o ∧ checkedT (l, l) o = true
            needs := fun l a => if checkedT (l, l) a = true then Set.univ else {a} })

noncomputable def menu : Menu cr where
  remove := true
  keep := false
  holder := 4
  D s := s.2 = true
  remove_feasible := Set.mem_univ _
  keep_feasible := Set.mem_univ _
  only_two l _ := by cases l <;> simp
  same_outside s hD b := by
    show sufM true s b = sufM false s b
    unfold sufM; simp [hD]
  spares_bad s _ _ b := by
    show sufM true s b ≤ sufM false s b
    unfold sufM; split_ifs <;> simp_all
  goods_only s _ _ b := by
    show sufM true s b ≤ sufM false s b
    unfold sufM; split_ifs <;> simp_all
  harm_suffering := ⟨(true, true), rfl, by decide, 2, by show sufM true (true, true) 2 < sufM false (true, true) 2; simp [sufM]⟩
  no_consent _ _ h := h

theorem step1_removal_model : Contract.VeiledProtects cr true ∧ ¬ Contract.VeiledProtects cr false :=
  step1_removal menu

end Model

end Lex.Inst.Removal
