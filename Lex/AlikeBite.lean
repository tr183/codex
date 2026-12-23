import Lex.EqualRights

namespace Lex.AlikeBite

open Contract EqualRights EqualRights.Worlds
open EqualRights.Worlds.NonRivalW (w justified_iff)

noncomputable abbrev NC := EqualRights.Worlds.NonRivalW.C

def mir (l : Finset (Fin 4)) : Finset (Fin 4) := l.map (Equiv.swap (0 : Fin 4) 1).toEmbedding

theorem mem_mir (l : Finset (Fin 4)) (c : Fin 4) : c ∈ mir l ↔ Equiv.swap (0 : Fin 4) 1 c ∈ l := by
  unfold mir
  rw [Finset.mem_map_equiv, Equiv.symm_swap]

theorem mir_mir (l : Finset (Fin 4)) : mir (mir l) = l := by
  ext c
  rw [mem_mir, mem_mir, Equiv.swap_apply_self]

noncomputable def swap01 : SwapOf NC (0 : Fin 4) (1 : Fin 4) where
  act := ⟨mir, mir, mir_mir, mir_mir⟩
  τ := Equiv.refl _
  prob_τ _ := rfl
  capable_σ _ := Iff.rfl
  feasible_act _ := iff_of_true (Set.mem_univ _) (Set.mem_univ _)
  welfare_act l s c := by
    change w (mir l) s c - 0 = w l s _ - 0
    simp only [w, mem_mir]
    congr!
  suffering_act _ _ _ := rfl
  holds_act l c _ := by
    change c ∈ mir l ↔ _ ∈ l
    rw [mem_mir]
    exact iff_of_eq (by congr!)
  power_act _ _ _ _ := rfl

theorem alike01 : AlikeV NC (0 : Fin 4) (1 : Fin 4) := alikeV_of_swapOf (by simp [chanceW]) swap01

abbrev only0 : Finset (Fin 4) := {0}

theorem only0_breaks : ¬ EqualRightsAmong NC (AlikeV NC) only0 := fun h =>
  absurd ((h (0 : Fin 2) (0 : Fin 4) (1 : Fin 4) trivial trivial alike01).1 (Finset.mem_singleton_self 0))
    (by change ¬ (1 : Fin 4) ∈ ({0} : Finset (Fin 4)); decide)

theorem premiseAmong : PremiseAmong NC (AlikeV NC) := ⟨fun r => Or.inl (NonRivalW.nonRival r)⟩

theorem bites : PremiseAmong NC (AlikeV NC) ∧ NC.Justified Finset.univ ∧
    EqualRightsAmong NC (AlikeV NC) Finset.univ ∧
    ¬ EqualRightsAmong NC (AlikeV NC) only0 ∧ ¬ NC.Justified only0 :=
  ⟨premiseAmong, NonRivalW.justified_univ, equalRightsAmong NonRivalW.justified_univ premiseAmong, only0_breaks,
    fun h => by
      have := (justified_iff only0).1 h
      exact absurd (this ▸ Finset.mem_univ (1 : Fin 4) : (1 : Fin 4) ∈ only0) (by decide)⟩

theorem fails_within (I : Institutions NC) (t : ℝ) :
    PremiseAmong NC (AlikeV NC) ∧ only0 ∈ OrderL NC I t [{only0}] ∧
      ¬ EqualRightsAmong NC (AlikeV NC) only0 := by
  refine ⟨premiseAmong, ?_, only0_breaks⟩
  have hfin : (NC.feasible).Finite := Set.toFinite (Set.univ : Set (Finset (Fin 4)))
  obtain ⟨l, hl⟩ := orderL_nonempty (C := NC) I t [{only0}] hfin ⟨only0, Set.mem_univ _⟩
  have h := orderL_mem_rules hl ⟨only0, Set.mem_univ _, fun R hR => by
    rw [List.mem_singleton] at hR; subst hR; exact Set.mem_singleton _⟩ {only0} (List.mem_singleton.2 rfl)
  rw [Set.mem_singleton_iff] at h
  exact h ▸ hl

end Lex.AlikeBite
