import Lex.Antitrust
import Lex.Employment
import Lex.RegCivil

namespace Lex.GoodsRules

open Finset

noncomputable abbrev daysPay (P r : ℝ) (mine other : Bool) : ℝ := Employment.racePay P r mine other

theorem days_race_iff {P r : ℝ} (hr : 0 < r) :
    ((∀ o, daysPay P r false o < daysPay P r true o) ↔ 2 * r < P) ∧ daysPay P r true true < daysPay P r false false := by
  refine ⟨⟨fun h => ?_, fun h => (Employment.rat_race hr h).1⟩, ?_⟩
  · have := h true
    simp [daysPay, Employment.racePay] at this
    linarith
  · simp [daysPay, Employment.racePay]; linarith

theorem days_bar_prefers {φ : ℝ → ℝ} (hφ : Chooser φ) {P r : ℝ} (hr : 0 ≤ r) (hrP : r ≤ P) :
    φ (daysPay P r true false) + φ (daysPay P r false true) ≤ φ (daysPay P r false false) + φ (daysPay P r false false) := by
  have := RegCivil.cap_beats_lift hφ hr hrP
  simpa [daysPay, Employment.racePay] using this

example : daysPay 10 3 true true = 2 ∧ daysPay 10 3 false false = 5 ∧ daysPay 10 3 true false = 7 ∧ daysPay 10 3 false true = 0 := by
  norm_num [daysPay, Employment.racePay]

theorem share_pays_iff {b s e q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (he : e ≤ q * s) :
    (b < (1 - q) * (b + s) ↔ q * (b + s) < s) ∧ 0 ≤ q * (b + s) - e := by
  refine ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩, by nlinarith [mul_nonneg hq hb]⟩

theorem share_costs_creditors {b s q : ℝ} : (b + s) - (1 - q) * (b + s) = q * (b + s) := by ring

example : (1 - 1 / 2 : ℝ) * (0 + 20) = 10 ∧ (1 / 2 : ℝ) * (0 + 20) - 4 = 6 ∧
    ((0 : ℝ) < (1 - 1 / 2) * (0 + 20) ↔ (1 / 2 : ℝ) * (0 + 20) < 20) ∧ (0 : ℝ) ≤ 1 / 2 * (0 + 20) - 4 :=
  ⟨by norm_num, by norm_num, share_pays_iff le_rfl (by norm_num) (by norm_num)⟩

section Cover

variable {Ω : Type*} [Fintype Ω] {w harm held : Ω → ℝ} {R : ℝ}

theorem gap_costs_the_same : ∑ s, w s * held s + ∑ s, w s * (min R (harm s) - held s) = ∑ s, w s * min R (harm s) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem whole_costs_more (h : 0 < ∑ s, w s * held s) :
    ∑ s, w s * min R (harm s) < ∑ s, w s * held s + ∑ s, w s * min R (harm s) := by linarith

example : ∑ s : Fin 2, ![1 / 10, 9 / 10] s * ![60, 0] s + ∑ s : Fin 2, ![1 / 10, 9 / 10] s * (min 100 (![100, 0] s) - ![60, 0] s) = (10 : ℝ) := by
  simp [Fin.sum_univ_two]; norm_num

end Cover

section Needs

variable {ι : Type*} {B : Finset ι} {need bound : ι → ℝ} {F p c : ℝ}

theorem entry_iff_needs (hp : c < p) :
    F ≤ (p - c) * ∑ i ∈ B, (1 - bound i) * need i ↔ F / (p - c) ≤ ∑ i ∈ B, (1 - bound i) * need i := by
  rw [div_le_iff₀ (by linarith), mul_comm]

theorem least_share_that_blocks {s M : ℝ} (hp : c < p) (hM : ∑ i ∈ B, need i = M) (hM0 : 0 < M) :
    F ≤ (p - c) * ∑ i ∈ B, (1 - s) * need i ↔ s ≤ 1 - F / ((p - c) * M) := by
  have h : 0 < (p - c) * M := mul_pos (by linarith) hM0
  rw [← Finset.mul_sum, hM, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ h]
  constructor <;> intro h' <;> linarith

example : ¬ (90 : ℝ) ≤ (8 - 4) * ∑ _i : Fin 10, (1 - 9 / 10) * (10 : ℝ) ∧
    ¬ (90 : ℝ) ≤ (8 - 4) * ∑ i : Fin 10, (1 - (if i = 0 then 0 else 9 / 10)) * (10 : ℝ) ∧
    ¬ (250 : ℝ) ≤ (8 - 4) * ∑ _i : Fin 10, (1 - 2 / 5) * (10 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_const, card_univ, Fintype.card_fin]; norm_num
  · rw [Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero]; norm_num
  · rw [Finset.sum_const, card_univ, Fintype.card_fin]; norm_num

example : (5 : ℝ) ≤ (2 - 1) * ∑ _i : Fin 10, (1 - 1 / 2) * (1 : ℝ) ∧ ¬ (5 : ℝ) ≤ (2 - 1) * ∑ _i : Fin 10, (1 - 3 / 5) * (1 : ℝ) := by
  constructor
  · exact (least_share_that_blocks (M := 10) (by norm_num) (by simp) (by norm_num)).2 (by norm_num)
  · exact fun h => absurd ((least_share_that_blocks (M := 10) (by norm_num) (by simp) (by norm_num)).1 h) (by norm_num)

end Needs

end Lex.GoodsRules
