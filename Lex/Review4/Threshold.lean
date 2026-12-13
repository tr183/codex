/-
Lex.Review4.Threshold: the hypothesis `hties` of `DueProcess.Trial.threshold_justified` cannot be dropped.

`threshold_justified` says that a chooser's threshold rule (convict exactly where convicting gains for it) is
justified when the contract chooses among the rules and no evidence sits exactly on that chooser's threshold
(`hties : ∀ e, T.net φ e ≠ 0`). The outside review of 13 December 2026 gave a tie example; here it is as a
`DueProcess.Trial` in a model in which every axiom of `Lex.Axioms` holds (built with `DueProcess.mk`).

The model `CT`: three individuals and three equally likely states (chance `1/3` each); in state `s` the individual `s`
is the bad actor (G1, G2: each is bad with chance `1/3`). The accused is `0`, the victim `1`; individual `2` is
untouched by the rule. The evidence is uninformative (one observation, `Unit`), so the chance of guilt is `1/3`
(`pG_eq`, `pI_eq`). Everyone has chance and standing `1` and starts at `0`; a conviction costs the accused `1`, an
acquitted guilty accused costs the victim `3`. The rules are `∅` (acquit) and `univ` (convict), both feasible.

- The utilitarian's net value of convicting is `0` (`net_id`), so its positive-net threshold rule acquits
  (`thr_id`).
- Acquittal leaves the positions (accused and victim, over the three states) at `(−3, 0, 0, 0, 0, 0)` and conviction
  at `(−1, −1, −1, 0, 0, 0)` (individual `2` is at `0` throughout under both); every nondecreasing concave chooser
  weakly prefers conviction (`net_nonneg`: `3 φ(−1) ≥ φ(−3) + 2 φ(0)` by concavity), and `φ(x) = min(x, −2)`
  strictly (`net_min`). So conviction is superior to acquittal (`convict_superior`), and the utilitarian's threshold
  rule is not justified (`thr_id_not_justified`), although every hypothesis of `threshold_justified` except `hties`
  holds (`hties_fails`, `all_rules`).
- Hence `threshold_justified` without `hties` is false (`hties_needed`). The same comparison on the six positions
  alone, as numbers: `positions_dominated`.

So a tied optimum of one chooser need not be justified: a selection among tied optima must itself be undominated.
-/
import Lex.DueProcess

open Finset

namespace Lex.Review4.Threshold

open DueProcess
open Worlds (humans upto_humans)

/-- Of three individuals, each differs from the next. -/
theorem fin3_ne_succ (k : Fin 3) : ¬ k = k + 1 := by fin_cases k <;> decide

/-- Of three individuals, the next differs from each. -/
theorem fin3_succ_ne (k : Fin 3) : ¬ k + 1 = k := by fin_cases k <;> decide

/-- The suffering in the tie model under the rule `r`: the accused `0` bears the sanction `1` when convicted; the
victim `1` bears the harm `3` when the accused is guilty (state `0`) and acquitted; individual `2` nothing. -/
noncomputable def σT (r : Finset Unit) (s b : Fin 3) : ℝ :=
  if b = 0 then (if () ∈ r then 1 else 0) else if b = 1 then (if s = 0 ∧ () ∉ r then 3 else 0) else 0

theorem σT_nonneg (r : Finset Unit) (s b : Fin 3) : 0 ≤ σT r s b := by
  unfold σT
  split_ifs <;> norm_num

/-- **The tie model**: every axiom of `Lex.Axioms` holds (`DueProcess.mk`). -/
noncomputable abbrev CT : Contract (humans 3) :=
  mk (Finset Unit) (Fin 3) Unit (fun _ => 1 / 3) (fun _ => by norm_num) (fun s b => s = b)
    (fun s => ⟨s, rfl⟩) (fun s => ⟨s + 1, fin3_ne_succ s⟩) (fun b => ⟨⟨b, rfl⟩, b + 1, fin3_succ_ne b⟩)
    (fun b b' => by
      simp only [sum_filter, Fin.sum_univ_three]
      fin_cases b <;> fin_cases b' <;> simp)
    σT σT_nonneg (fun _ _ _ => ())

/-- **The tie trial**: uninformative evidence, sanction `1`, harm `3`, both parties starting at `0`. -/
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

/-- Every feasible law is a rule of the trial: the contract chooses among the rules. -/
theorem all_rules : ∀ l ∈ CT.feasible, ∃ r, l = TT.law r := fun l _ => ⟨l, rfl⟩

/-- The chance that the accused is guilty and the court sees the (only) evidence: `1/3`. -/
theorem pG_eq : TT.pG () = 1 / 3 := by
  simp [Trial.pG, TT]

/-- The chance that the accused is innocent and the court sees it: `2/3`. -/
theorem pI_eq : TT.pI () = 2 / 3 := by
  simp [Trial.pI, TT, Fin.sum_univ_three]
  norm_num

/-- A chooser's net gain from convicting: `(3 φ(−1) − φ(−3) − 2 φ(0)) / 3`. -/
theorem net_eq (φ : ℝ → ℝ) : TT.net φ () = (3 * φ (-1) - φ (-3) - 2 * φ 0) / 3 := by
  simp only [Trial.net, Trial.cost₂, Trial.cost₁, pG_eq, pI_eq]
  simp [TT]
  ring_nf

/-- **The utilitarian's net value of conviction is `0`**: the tie. -/
theorem net_id : TT.net id () = 0 := by
  rw [net_eq]
  norm_num

/-- **The utilitarian's positive-net rule acquits.** -/
theorem thr_id : TT.thr id = ∅ :=
  filter_false_of_mem fun e _ => by cases e; rw [net_id]; exact lt_irrefl 0

/-- `threshold_justified`'s hypothesis `hties` fails for the utilitarian here. -/
theorem hties_fails : ¬ ∀ e, TT.net id e ≠ 0 := fun h => h () net_id

/-- **Every chooser weakly gains from convicting** (concavity: `−1` is `1/3` of the way from `0` to `−3`). -/
theorem net_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ TT.net φ () := by
  have h := hφ.2.2 (Set.mem_univ (-3 : ℝ)) (Set.mem_univ (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : (1 / 3 : ℝ) * (-3) + 2 / 3 * 0 = -1 := by norm_num
  rw [e] at h
  rw [net_eq]
  linarith

/-- **The chooser `min (·) (−2)` gains strictly from convicting**: its net gain is `1/3`. -/
theorem net_min : 0 < TT.net (fun x => min x (-2)) () := by
  rw [net_eq]
  norm_num [min_def]

/-- **Conviction is superior to acquittal**: every chooser weakly prefers it, `min (·) (−2)` strictly. -/
theorem convict_superior : CT.Superior (TT.law univ) (TT.law ∅) := by
  have hg : ∀ φ, TT.gain φ univ = TT.net φ () := fun φ => by
    simp [Trial.gain]
  have h0 : ∀ φ, TT.gain φ ∅ = 0 := fun φ => by simp [Trial.gain]
  refine (TT.superior_iff _ _).2 ⟨fun φ hφ => ?_, fun x => min x (-2), chooser_min (-2), ?_⟩
  · rw [hg, h0]
    exact net_nonneg hφ
  · rw [hg, h0]
    exact net_min

/-- **The utilitarian's threshold rule is not justified.** -/
theorem thr_id_not_justified : ¬ CT.Justified (TT.law (TT.thr id)) := by
  rw [thr_id]
  exact fun hj => hj.2 _ (Set.mem_univ _) convict_superior

/-- **`hties` cannot be dropped from `DueProcess.Trial.threshold_justified`.** There is a contract in which every
axiom holds and a trial among whose rules it chooses, where the utilitarian (a chooser) has net value `0` on the
evidence, and its threshold rule is not justified. -/
theorem hties_needed : ∃ (C : Contract (humans 3)) (T : Trial C Unit),
    (∀ l ∈ C.feasible, ∃ r, l = T.law r) ∧ T.net id () = 0 ∧ T.thr id = ∅ ∧
      ¬ C.Justified (T.law (T.thr id)) :=
  ⟨CT, TT, all_rules, net_id, thr_id, thr_id_not_justified⟩

/-- **`threshold_justified` without `hties` is false.** -/
theorem threshold_justified_without_hties_false :
    ¬ ∀ (C : Contract (humans 3)) (T : Trial C Unit), (∀ l ∈ C.feasible, ∃ r, l = T.law r) →
      ∀ φ, Chooser φ → C.Justified (T.law (T.thr φ)) :=
  fun h => thr_id_not_justified (h CT TT all_rules id chooser_id)

/-- **The six positions, as numbers** (clean): acquittal `(−3, 0, 0, 0, 0, 0)` and conviction
`(−1, −1, −1, 0, 0, 0)` have the same total (the utilitarian's tie), every nondecreasing concave chooser weakly
prefers conviction, and `min (·) (−2)` strictly. -/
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
