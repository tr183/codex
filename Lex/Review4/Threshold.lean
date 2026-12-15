import Lex.DueProcess

open Finset

namespace Lex.Review4.Threshold

open DueProcess
open Worlds (humans upto_humans)

theorem fin3_ne_succ (k : Fin 3) : ¬ k = k + 1 := by fin_cases k <;> decide

theorem fin3_succ_ne (k : Fin 3) : ¬ k + 1 = k := by fin_cases k <;> decide

noncomputable def σT (r : Finset Unit) (s b : Fin 3) : ℝ :=
  if b = 0 then (if () ∈ r then 1 else 0) else if b = 1 then (if s = 0 ∧ () ∉ r then 3 else 0) else 0

theorem σT_nonneg (r : Finset Unit) (s b : Fin 3) : 0 ≤ σT r s b := by
  unfold σT
  split_ifs <;> norm_num

noncomputable abbrev CT : Contract (humans 3) :=
  mk (Finset Unit) (Fin 3) Unit (fun _ => 1 / 3) (fun _ => by norm_num) (fun s b => s = b)
    (fun s => ⟨s, rfl⟩) (fun s => ⟨s + 1, fin3_ne_succ s⟩) (fun b => ⟨⟨b, rfl⟩, b + 1, fin3_succ_ne b⟩)
    (fun b b' => by
      simp only [sum_filter, Fin.sum_univ_three]
      fin_cases b <;> fin_cases b' <;> simp)
    σT σT_nonneg (fun _ _ _ => ())

noncomputable def TT : Trial CT Unit where
  ev _ := ()
  accused := 0
  victim := 1
  accused_actor := trivial
  accused_ne_victim := by decide
  law r := r
  law_feasible _ := Set.mem_univ _
  wA := 0
  pen := 1
  wV := 0
  harm := 3
  pen_pos := one_pos
  harm_pos := by norm_num
  welfare_accused r s := by
    by_cases h : () ∈ r <;> simp [h, σT]
  welfare_victim r s := by
    by_cases h1 : s = 0 <;> by_cases h2 : () ∈ r <;> simp [h1, h2, σT]
  welfare_other r s b h0 h1 := by
    simp [σT, h0, h1]

theorem all_rules : ∀ l ∈ CT.feasible, ∃ r, l = TT.law r := fun l _ => ⟨l, rfl⟩

theorem pG_eq : TT.pG () = 1 / 3 := by
  simp [Trial.pG, TT]

theorem pI_eq : TT.pI () = 2 / 3 := by
  simp [Trial.pI, TT, Fin.sum_univ_three]
  norm_num

theorem net_eq (φ : ℝ → ℝ) : TT.net φ () = (3 * φ (-1) - φ (-3) - 2 * φ 0) / 3 := by
  simp only [Trial.net, Trial.cost₂, Trial.cost₁, pG_eq, pI_eq]
  simp [TT]
  ring_nf

theorem net_id : TT.net id () = 0 := by
  rw [net_eq]
  norm_num

theorem thr_id : TT.thr id = ∅ :=
  filter_false_of_mem fun e _ => by cases e; rw [net_id]; exact lt_irrefl 0

theorem hties_fails : ¬ ∀ e, TT.net id e ≠ 0 := fun h => h () net_id

theorem net_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ TT.net φ () := by
  have h := hφ.2.2 (Set.mem_univ (-3 : ℝ)) (Set.mem_univ (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : (1 / 3 : ℝ) * (-3) + 2 / 3 * 0 = -1 := by norm_num
  rw [e] at h
  rw [net_eq]
  linarith

theorem net_min : 0 < TT.net (fun x => min x (-2)) () := by
  rw [net_eq]
  norm_num [min_def]

theorem convict_superior : CT.Superior (TT.law univ) (TT.law ∅) := by
  have hg : ∀ φ, TT.gain φ univ = TT.net φ () := fun φ => by
    simp [Trial.gain]
  have h0 : ∀ φ, TT.gain φ ∅ = 0 := fun φ => by simp [Trial.gain]
  refine (TT.superior_iff _ _).2 ⟨fun φ hφ => ?_, fun x => min x (-2), chooser_min (-2), ?_⟩
  · rw [hg, h0]
    exact net_nonneg hφ
  · rw [hg, h0]
    exact net_min

theorem thr_id_not_justified : ¬ CT.Justified (TT.law (TT.thr id)) := by
  rw [thr_id]
  exact fun hj => hj.2 _ (Set.mem_univ _) convict_superior

theorem hties_needed : ∃ (C : Contract (humans 3)) (T : Trial C Unit),
    (∀ l ∈ C.feasible, ∃ r, l = T.law r) ∧ T.net id () = 0 ∧ T.thr id = ∅ ∧
      ¬ C.Justified (T.law (T.thr id)) :=
  ⟨CT, TT, all_rules, net_id, thr_id, thr_id_not_justified⟩

theorem threshold_justified_without_hties_false :
    ¬ ∀ (C : Contract (humans 3)) (T : Trial C Unit), (∀ l ∈ C.feasible, ∃ r, l = T.law r) →
      ∀ φ, Chooser φ → C.Justified (T.law (T.thr φ)) :=
  fun h => thr_id_not_justified (h CT TT all_rules id chooser_id)

theorem positions_dominated :
    (∑ j, (![-3, 0, 0, 0, 0, 0] : Fin 6 → ℝ) j = ∑ j, (![-1, -1, -1, 0, 0, 0] : Fin 6 → ℝ) j) ∧
      (∀ φ : ℝ → ℝ, Chooser φ →
        ∑ j, φ ((![-3, 0, 0, 0, 0, 0] : Fin 6 → ℝ) j) ≤ ∑ j, φ ((![-1, -1, -1, 0, 0, 0] : Fin 6 → ℝ) j)) ∧
      ∑ j, min ((![-3, 0, 0, 0, 0, 0] : Fin 6 → ℝ) j) (-2) <
        ∑ j, min ((![-1, -1, -1, 0, 0, 0] : Fin 6 → ℝ) j) (-2) := by
  refine ⟨?_, fun φ hφ => ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    norm_num
  · have h := hφ.2.2 (Set.mem_univ (-3 : ℝ)) (Set.mem_univ (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
    simp only [smul_eq_mul] at h
    have e : (1 / 3 : ℝ) * (-3) + 2 / 3 * 0 = -1 := by norm_num
    rw [e] at h
    simp [Fin.sum_univ_succ]
    linarith
  · simp [Fin.sum_univ_succ]
    norm_num

end Lex.Review4.Threshold
