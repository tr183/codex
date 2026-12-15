import Lex.Evidence
import Lex.CriminalProcedure

open Finset

namespace Lex.CounterCourts

section Civil

open Worlds Evidence Evidence.Models

noncomputable def civσW (LC LD M : ℝ) (r : Finset Bool) (s : Fin 3 × (Bool × Bool)) (k : Fin 3) : ℝ :=
  civσ LC LD r s k + if k = 1 then M else 0

theorem civσW_nonneg {LC LD M : ℝ} (hC : 0 ≤ LC) (hD : 0 ≤ LD) (hM : 0 ≤ M) (r : Finset Bool)
    (s : Fin 3 × (Bool × Bool)) (k : Fin 3) : 0 ≤ civσW LC LD M r s k := by
  unfold civσW
  have := civσ_nonneg hC hD r s k
  split_ifs <;> linarith

noncomputable def civTW (a b LC LD M : ℝ) (ha : 0 < a) (hb : 0 < b) (hC : 0 < LC) (hD : 0 < LD) (hM : 0 ≤ M) :
    CivilTrial (Humans3.mk3 (Finset Bool) (Bool × Bool) (civq a b) (civq_pos ha hb) (civσW LC LD M)
      (civσW_nonneg hC.le hD.le hM)) Bool where
  ev s := s.2.2
  valid s := s.2.1 = true
  claimant := 0
  defendant := 1
  claimant_ne_defendant := by decide
  law r := r
  law_feasible _ := Set.mem_univ _
  wC := 0
  lossC := LC
  wD := -M
  lossD := LD
  lossC_pos := hC
  lossD_pos := hD
  welfare_claimant r s := by
    obtain ⟨k, v, e⟩ := s
    show -civσW LC LD M r (k, v, e) 0 = _
    cases v <;> by_cases h : e ∈ r <;> simp [civσW, civσ, h]
  welfare_defendant r s := by
    obtain ⟨k, v, e⟩ := s
    show -civσW LC LD M r (k, v, e) 1 = _
    cases v <;> by_cases h : e ∈ r <;> simp [civσW, civσ, h] <;> ring
  welfare_other r s b h0 h1 := by
    show -civσW LC LD M r s b = -civσW LC LD M ∅ s b
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [civσW, civσ]

noncomputable abbrev TW := civTW 2 1 1 1 4 two_pos one_pos one_pos one_pos (by norm_num)

theorem TW_pV_true : TW.pV true = 3 * 2 := by
  simp [CivilTrial.pV, civTW, civq, Fintype.sum_prod_type]

theorem TW_pV_false : TW.pV false = 3 * 1 := by
  simp [CivilTrial.pV, civTW, civq, Fintype.sum_prod_type]

theorem TW_pN_true : TW.pN true = 3 * 1 := by
  simp [CivilTrial.pN, civTW, civq, Fintype.sum_prod_type]

theorem TW_pN_false : TW.pN false = 3 * 2 := by
  simp [CivilTrial.pN, civTW, civq, Fintype.sum_prod_type]

theorem TW_net (φ : ℝ → ℝ) (e : Bool) : TW.net φ e =
    (φ 0 - φ (0 - 1)) * (if e then 3 * 2 else 3 * 1) - (φ (-4) - φ (-4 - 1)) * (if e then 3 * 1 else 3 * 2) := by
  cases e <;> simp only [CivilTrial.net, CivilTrial.cost₁, CivilTrial.cost₂, TW_pV_true, TW_pV_false, TW_pN_true,
    TW_pN_false] <;> simp [civTW]

theorem civil_unequal_start :
    ∃ (C : Contract (humans 3)) (T : CivilTrial C Bool), BadMinority C ∧
      C.chance T.claimant = C.chance T.defendant ∧ T.lossC = T.lossD ∧ T.wC ≠ T.wD ∧ ¬ T.Symmetric ∧
      T.post true = 2 / 3 ∧ T.post false = 1 / 3 ∧ T.prep = {true} ∧
      C.Justified (T.law {true}) ∧ C.Justified (T.law ∅) := by
  have hall : ∀ l ∈ (Humans3.mk3 (Finset Bool) (Bool × Bool) (civq 2 1) (civq_pos two_pos one_pos)
      (civσW 1 1 4) (civσW_nonneg zero_le_one zero_le_one (by norm_num))).feasible, ∃ r, l = TW.law r :=
    fun l _ => ⟨l, rfl⟩
  have hprep : TW.prep = {true} := by
    ext e
    cases e <;> simp [CivilTrial.mem_prep, TW_pV_true, TW_pV_false, TW_pN_true, TW_pN_false]
  have hthrU : TW.thr id = {true} := by
    ext e
    simp only [CivilTrial.thr, mem_filter, mem_univ, true_and, mem_singleton]
    rw [TW_net]
    cases e <;> norm_num
  have hthrM : TW.thr (fun x => min x (-2)) = ∅ := by
    ext e
    simp only [CivilTrial.thr, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt]
    rw [TW_net]
    cases e <;> norm_num [min_def]
  refine ⟨_, TW, Humans3.mk3_badMinority, rfl, rfl, by norm_num [TW, civTW], fun h => by
    have := h.w_eq; norm_num [TW, civTW] at this, ?_, ?_, hprep, ?_, ?_⟩
  · rw [CivilTrial.post, TW_pV_true, TW_pN_true]; norm_num
  · rw [CivilTrial.post, TW_pV_false, TW_pN_false]; norm_num
  · rw [← hthrU]
    exact TW.threshold_justified hall chooser_id fun e => by rw [TW_net]; cases e <;> norm_num
  · rw [← hthrM]
    exact TW.threshold_justified hall (chooser_min (-2)) fun e => by
      rw [TW_net]; cases e <;> norm_num [min_def]

end Civil

section Quota

noncomputable def lik (a : ℝ) (v : Bool) : ℝ := if v then a else 1 - a

noncomputable def post2 (p : ℝ) (a b : Fin 2 → ℝ) (v : Fin 2 → Bool) : ℝ :=
  p * lik (a 0) (v 0) * lik (a 1) (v 1) /
    (p * lik (a 0) (v 0) * lik (a 1) (v 1) + (1 - p) * lik (b 0) (v 0) * lik (b 1) (v 1))

def guilty (v : Fin 2 → Bool) : ℕ := (if v 0 then 1 else 0) + (if v 1 then 1 else 0)

noncomputable def aM : Fin 2 → ℝ := ![9 / 10, 3 / 5]
noncomputable def bM : Fin 2 → ℝ := ![1 / 10, 2 / 5]

theorem post_GI : post2 (1 / 3) aM bM ![true, false] = 3 / 4 := by
  norm_num [post2, lik, aM, bM]

theorem post_IG : post2 (1 / 3) aM bM ![false, true] = 1 / 13 := by
  norm_num [post2, lik, aM, bM]

theorem quota_fails_heterogeneous :
    ¬ ∃ k : ℕ, ∀ v : Fin 2 → Bool, (2 / 3 < post2 (1 / 3) aM bM v ↔ k ≤ guilty v) := by
  rintro ⟨k, hk⟩
  have h1 := hk ![true, false]
  have h2 := hk ![false, true]
  rw [post_GI] at h1
  rw [post_IG] at h2
  have g1 : guilty ![true, false] = 1 := by decide
  have g2 : guilty ![false, true] = 1 := by decide
  rw [g1] at h1
  rw [g2] at h2
  have hk1 : k ≤ 1 := h1.1 (by norm_num)
  have : ¬ (2 / 3 : ℝ) < 1 / 13 := by norm_num
  exact this (h2.2 hk1)

end Quota

section Plea

def PleadsC (P q S c : ℝ) : Prop := P < q * S + c

theorem pleadsC_zero {P q S : ℝ} : PleadsC P q S 0 ↔ CriminalProcedure.Pleads P q S := by
  simp [PleadsC, CriminalProcedure.Pleads]

theorem plea_cap_fails_with_trial_cost {e S c : ℝ} (hc : 0 < c) :
    PleadsC ((1 - (1 - e)) * S) e S c ∧ ¬ CriminalProcedure.Pleads ((1 - (1 - e)) * S) e S := by
  refine ⟨?_, ?_⟩
  · unfold PleadsC; nlinarith
  · unfold CriminalProcedure.Pleads; nlinarith

theorem plea_cap_with_cost_iff {e S c δ : ℝ} (hS : 0 < S) :
    ¬ PleadsC ((1 - δ) * S) e S c ↔ δ ≤ 1 - e - c / S := by
  unfold PleadsC
  have key : 1 - e - c / S = ((1 - e) * S - c) / S := by
    rw [sub_div, mul_div_assoc, div_self hS.ne', mul_one]
  rw [not_lt, key, le_div_iff₀ hS]
  constructor <;> intro h <;> nlinarith

theorem plea_instance : PleadsC ((1 - (1 - 1 / 10)) * 10) (1 / 10) 10 (1 / 2) := by
  norm_num [PleadsC]

end Plea

end Lex.CounterCourts
