import Lex.CascadeSplitsV
import Lex.PairModels
import Lex.OrdinalSuffering

namespace Lex.CascadeSplitsV

open Contract MinCascade Concentration Concentration.Models CascadePlain

variable {compt : cMon.State → Concentration.Models.world.Being → Prop} {t : ℝ}

theorem mon_suffering_many (s : cMon.State) (b : Concentration.Models.world.Being) : cMon.suffering false s b = 0 := by
  show max (-(wel gM wM false s)) 0 = 0
  unfold wel; split_ifs <;> norm_num [gM, wM]

theorem mon_suff : SufferingTest cMon id {false, true} false ∧ ¬ SufferingTest cMon id {false, true} true := by
  have hle : ∀ s b, cMon.suffering false s b ≤ cMon.suffering true s b := fun s b => by
    rw [mon_suffering_many]; exact cMon.suffering_nonneg true s b
  constructor
  · refine PairModels.suff_pass fun l' hl' s b => ?_
    rcases hl' with rfl | hl'
    · exact le_rfl
    · rw [Set.mem_singleton_iff.1 hl']; exact hle s b
  · refine PairModels.suff_fail (lo := false) (Or.inl rfl) hle ⟨((0 : Fin 2), (1 : Fin 2)), (0 : Fin 2), ?_⟩ ?_
    · rw [mon_suffering_many]
      show 0 < max (-(wel gM wM true ((0 : Fin 2), (1 : Fin 2)))) 0
      norm_num [wel, gM, wM]
    · intro hp
      obtain ⟨T, hT⟩ := (hp.apply (fun x => min x 0) (chooser_min 0)).and (Filter.eventually_ge_atTop 0) |>.exists
      have h1 := hT.1
      refine absurd h1 (not_le.2 ?_)
      unfold valueP
      refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_
        (Contract.weight_pos s b).le) ⟨((0 : Fin 2), (1 : Fin 2)), cMon.mem_states _, ?_⟩
      · show min (wel gM wM true s) 0 ≤ min (wel gM wM false s) 0
        have : wel gM wM false s = 3 := by unfold wel; split_ifs <;> norm_num [gM, wM]
        rw [this, min_eq_right (by norm_num : (0 : ℝ) ≤ 3)]; exact min_le_right _ _
      · refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos _ b).le)
          ⟨(0 : Fin 2), (World.mem_upto (W := Concentration.Models.world)).2 (Nat.zero_le T),
            mul_lt_mul_of_pos_left ?_ (Contract.weight_pos _ _)⟩
        · show min (wel gM wM true ((0 : Fin 2), (1 : Fin 2))) 0 ≤ min (wel gM wM false ((0 : Fin 2), (1 : Fin 2))) 0
          norm_num [wel, gM, wM]
        · show min (wel gM wM true ((0 : Fin 2), (1 : Fin 2))) 0 < min (wel gM wM false ((0 : Fin 2), (1 : Fin 2))) 0
          norm_num [wel, gM, wM]

theorem mon_floor : (Floor cMon t false ↔ t ≤ 3) ∧ (Floor cMon t true ↔ t ≤ -1) := by
  constructor
  · exact floor_iff_of_min (C := cMon) (l := false)
      (fun s b => by show (3 : ℝ) ≤ wel gM wM false s; unfold wel; split_ifs <;> norm_num [gM, wM])
      ((0 : Fin 2), (0 : Fin 2)) (0 : Fin 2) (by show wel gM wM false ((0 : Fin 2), (0 : Fin 2)) = 3; norm_num [wel, gM]) t
  · exact floor_iff_of_min (C := cMon) (l := true)
      (fun s b => by show (-1 : ℝ) ≤ wel gM wM true s; unfold wel; split_ifs <;> norm_num [gM, wM])
      ((0 : Fin 2), (1 : Fin 2)) (0 : Fin 2) (by show wel gM wM true ((0 : Fin 2), (1 : Fin 2)) = -1; norm_num [wel, gM, wM]) t

theorem mon_tests : (∀ l : Bool, FreedomTest cMon compt l ∧ RightsTest cMon l) ∧
    SufferingTest cMon id {false, true} false ∧ ¬ SufferingTest cMon id {false, true} true ∧
    (Floor cMon t true → Floor cMon t false) :=
  ⟨fun l => ⟨freedomTest_of_free cMon (l := l) fun _ _ => trivial, PairModels.rights_all (C := cMon) (l := l) fun _ _ => trivial⟩,
    mon_suff.1, mon_suff.2, fun h => mon_floor.1.2 (by linarith [mon_floor.2.1 h])⟩

theorem mon_od : OrderOfDecision cMon id {l | cMon.Justified l} compt t = {false} := by
  rw [mon_J]
  obtain ⟨hfr, hs, hn, hfl⟩ := mon_tests (compt := compt) (t := t)
  refine PairModels.od_left ⟨fun P hP h => ?_, _, (PairModels.mem_odTests cMon).2 (Or.inl rfl), hs, hn⟩
  rcases (PairModels.mem_odTests cMon).1 hP with rfl | rfl | rfl | rfl
  exacts [hs, (hfr false).1, (hfr false).2, hfl h]

end Lex.CascadeSplitsV
