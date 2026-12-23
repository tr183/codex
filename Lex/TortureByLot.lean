import Lex.AveragedConvictions
import Lex.MovePair
import Lex.AmountDue

namespace Lex.TortureByLot

open Finset FiniteLots
open Lex.LevelRange (lev)

section General

variable {ι : Type*} {P : Finset ι} {w x₀ x₁ : ι → ℝ} {c : ℝ}

def mix (x₀ x₁ : ι → ℝ) (c : ℝ) (i : ι) : ℝ := x₀ i + c * (x₁ i - x₀ i)

theorem mix_lt (hc : 0 < c) (i : ι) : mix x₀ x₁ c i < x₀ i ↔ x₁ i < x₀ i := by
  unfold mix; constructor <;> intro h <;> nlinarith

theorem lt_mix (hc : 0 < c) (i : ι) : x₀ i < mix x₀ x₁ c i ↔ x₀ i < x₁ i := by
  unfold mix; constructor <;> intro h <;> nlinarith

theorem small_lots_beat (hw : ∀ i ∈ P, 0 ≤ w i) (ht : ∑ i ∈ P, w i * x₀ i ≤ ∑ i ∈ P, w i * x₁ i)
    (hsep : ∀ i ∈ P, x₀ i < x₁ i → ∀ j ∈ P, x₁ j < x₀ j → x₀ i < x₀ j) (hg : ∃ i ∈ P, 0 < w i ∧ x₀ i < x₁ i) :
    ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ → Sup P w (mix x₀ x₁ c) x₀ := by
  classical

  obtain ⟨i₀, hi₀, hw₀, hlt₀⟩ := hg
  have hG : (P.filter fun i => x₀ i < x₁ i).Nonempty := ⟨i₀, mem_filter.2 ⟨hi₀, hlt₀⟩⟩
  obtain ⟨g, hgG, hgmax⟩ := exists_max_image _ x₀ hG
  rw [mem_filter] at hgG
  obtain ⟨m, hm1, hm2⟩ : ∃ m, x₀ g < m ∧ ∀ j ∈ P, x₁ j < x₀ j → m < x₀ j := by
    rcases (P.filter fun j => x₁ j < x₀ j).eq_empty_or_nonempty with he | hne
    · exact ⟨x₀ g + 1, by linarith, fun j hj h => absurd (mem_filter.2 ⟨hj, h⟩) (by rw [he]; exact notMem_empty _)⟩
    · obtain ⟨j, hj, hjmin⟩ := exists_min_image _ x₀ hne
      rw [mem_filter] at hj
      have h1 := hsep g hgG.1 hgG.2 j hj.1 hj.2
      exact ⟨(x₀ g + x₀ j) / 2, by linarith, fun j' hj' h => by linarith [hjmin j' (mem_filter.2 ⟨hj', h⟩)]⟩

  have hev : ∀ᶠ c in nhds (0 : ℝ), ∀ i ∈ P, (x₀ i < m → mix x₀ x₁ c i < m) ∧ (m < x₀ i → m < mix x₀ x₁ c i) := by
    refine (Finset.eventually_all P).2 fun i _ => ?_
    have hcont : Filter.Tendsto (fun c => mix x₀ x₁ c i) (nhds 0) (nhds (x₀ i)) := by
      have h : Continuous fun c => mix x₀ x₁ c i := by unfold mix; fun_prop
      simpa [mix] using h.tendsto 0
    rcases lt_trichotomy (x₀ i) m with h | h | h
    · filter_upwards [hcont.eventually_lt_const h] with c hc using ⟨fun _ => hc, fun h' => absurd h' (not_lt.2 h.le)⟩
    · exact Filter.Eventually.of_forall fun c => ⟨fun h' => absurd h' (not_lt.2 h.ge), fun h' => absurd h' (not_lt.2 h.le)⟩
    · filter_upwards [hcont.eventually_const_lt h] with c hc using ⟨fun h' => absurd h' (not_lt.2 h.le), fun _ => hc⟩
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨e / 2, by linarith, fun c hc0 hc1 => ?_⟩
  have h2 := hball (y := c) (by rw [Real.dist_eq, sub_zero, abs_of_pos hc0]; linarith)
  refine AmountDue.sup_of_separated (m := m) hw (fun i hi hlt => ((h2 i hi).2 (hm2 i hi ((mix_lt hc0 i).1 hlt))).le)
    (fun i hi hlt => ((h2 i hi).1 ?_).le) ?_ ⟨i₀, hi₀, hw₀, (lt_mix hc0 i₀).2 hlt₀⟩
  · exact (hgmax i (mem_filter.2 ⟨hi, (lt_mix hc0 i).1 hlt⟩)).trans_lt hm1
  · have e1 : ∑ i ∈ P, w i * mix x₀ x₁ c i = ∑ i ∈ P, w i * x₀ i + c * (∑ i ∈ P, w i * x₁ i - ∑ i ∈ P, w i * x₀ i) := by
      rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold mix; ring
    rw [e1]
    nlinarith [mul_nonneg hc0.le (sub_nonneg.2 ht)]

theorem no_lot_beats (hw : ∀ i ∈ P, 0 ≤ w i) {j : ι} (hj : j ∈ P) (hwj : 0 < w j) (hfall : x₁ j < x₀ j)
    (hlow : ∀ i ∈ P, x₀ i < x₁ i → x₀ j ≤ x₀ i) (hc : 0 < c) : ¬ Sup P w (mix x₀ x₁ c) x₀ := by
  intro h
  refine absurd (weak_iff_caps.1 h.1 (x₀ j)) (not_le.2 (sum_lt_sum (fun i hi => ?_) ⟨j, hj, ?_⟩))
  · refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    rcases le_or_gt (x₁ i) (x₀ i) with h1 | h1
    · exact min_le_min_right _ (by unfold mix; nlinarith)
    · rw [min_eq_right (hlow i hi h1)]; exact min_le_right _ _
  · refine mul_lt_mul_of_pos_left ?_ hwj
    rw [min_self]; exact (min_le_left _ _).trans_lt ((mix_lt hc j).2 hfall)

theorem expost_iff (hc : 0 < c) :
    ((∀ φ, Chooser φ → ∑ i ∈ P, w i * φ (x₀ i) ≤ c * ∑ i ∈ P, w i * φ (x₁ i) + (1 - c) * ∑ i ∈ P, w i * φ (x₀ i)) ∧
      ∃ φ, Chooser φ ∧ ∑ i ∈ P, w i * φ (x₀ i) < c * ∑ i ∈ P, w i * φ (x₁ i) + (1 - c) * ∑ i ∈ P, w i * φ (x₀ i)) ↔
      Sup P w x₁ x₀ := by
  have h1 : ∀ φ : ℝ → ℝ, (∑ i ∈ P, w i * φ (x₀ i) ≤ c * ∑ i ∈ P, w i * φ (x₁ i) + (1 - c) * ∑ i ∈ P, w i * φ (x₀ i) ↔
      ∑ i ∈ P, w i * φ (x₀ i) ≤ ∑ i ∈ P, w i * φ (x₁ i)) := fun φ => by constructor <;> intro h <;> nlinarith
  have h2 : ∀ φ : ℝ → ℝ, (∑ i ∈ P, w i * φ (x₀ i) < c * ∑ i ∈ P, w i * φ (x₁ i) + (1 - c) * ∑ i ∈ P, w i * φ (x₀ i) ↔
      ∑ i ∈ P, w i * φ (x₀ i) < ∑ i ∈ P, w i * φ (x₁ i)) := fun φ => by constructor <;> intro h <;> nlinarith
  exact and_congr (forall₂_congr fun φ _ => h1 φ) (exists_congr fun φ => and_congr_right fun _ => h2 φ)

theorem expost_not (hw : ∀ i ∈ P, 0 ≤ w i) {j : ι} (hj : j ∈ P) (hwj : 0 < w j) (hlow : ∀ i ∈ P, x₁ j < x₀ i) :
    ¬ Sup P w x₁ x₀ := by
  obtain ⟨m, hm, hmin⟩ := exists_min_image P x₀ ⟨j, hj⟩
  intro h
  refine absurd (weak_iff_caps.1 h.1 (x₀ m)) (not_le.2 (sum_lt_sum (fun i hi => ?_) ⟨j, hj, ?_⟩))
  · rw [min_eq_right (hmin i hi)]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i hi)
  · rw [min_eq_right (hmin j hj)]; exact mul_lt_mul_of_pos_left ((min_le_left _ _).trans_lt (hlow m hm)) hwj

end General

noncomputable abbrev cs : ℝ → Fin 2 → ℝ := lev (fun c => -3 / 2 - 3 / 2 * c) (fun c => 0 - 2 * (1 - c))

theorem case_ends : cs 0 = ![-3 / 2, -2] ∧ cs 1 = ![-3, 0] := by
  constructor <;> funext i <;> fin_cases i <;> norm_num [cs, lev]

variable {c : ℝ}

theorem case_beats (hc : 0 < c) : Sup univ ![1, 1] (cs c) (cs 0) ↔ c ≤ 1 / 3 := by
  have h := MovePair.move_sup_iff (P := 1) (Q := 1) (z := -2) (h := 2 * c) (y := -3 / 2) (k := 3 / 2 * c) one_pos one_pos
    (by linarith) (by linarith)
  have e : cs c = ![-3 / 2 - 3 / 2 * c, -2 + 2 * c] := by
    funext i; fin_cases i
    · rfl
    · show (0 : ℝ) - 2 * (1 - c) = -2 + 2 * c; ring
  rw [e, case_ends.1, LevelRange.sup_swap, h]
  constructor
  · rintro ⟨⟨-, h1, -⟩, -⟩; linarith
  · intro h1; exact ⟨⟨by linarith, by linarith, by linarith⟩, fun h2 => by linarith [h2.2.1]⟩

theorem case_left (hc : c ∈ Set.Icc (0 : ℝ) 1) : (∀ c' ∈ Set.Icc (0 : ℝ) 1, ¬ Sup univ ![1, 1] (cs c') (cs c)) ↔ 1 / 7 ≤ c := by
  have hb : AveragedConvictions.bar (-3 / 2) (3 / 2) 0 2 = 1 / 7 := by unfold AveragedConvictions.bar; norm_num
  have hsh := AveragedConvictions.lots_shape (S := Set.Icc 0 1) (χA := 1) (χV := 1) (wA := -3 / 2) (s := 3 / 2) (wV := 0) (h := 2)
    (p := 1) (m := 1) (by norm_num) two_pos one_pos (by norm_num) subset_rfl ⟨zero_le_one, le_rfl⟩
    AveragedConvictions.bar_mem (Or.inr ⟨by norm_num, rfl⟩)
  rw [hb, one_mul] at hsh
  rw [LevelRange.menu_iff hsh hc, min_eq_right (by norm_num), max_eq_left (by norm_num)]
  exact and_iff_left hc.2

theorem case_level : cs (1 / 7) = ![-12 / 7, -12 / 7] := by funext i; fin_cases i <;> norm_num [cs, lev]

theorem shallow : Sup univ ![1, 1] ![-3, 0] ![-3 / 2, -4] := by
  have h := (MovePair.move_sup_iff (P := 1) (Q := 1) (z := -4) (h := 4) (y := -3 / 2) (k := 3 / 2) one_pos one_pos (by norm_num)
    (by norm_num)).2 (by norm_num)
  rw [LevelRange.sup_swap]
  norm_num at h ⊢
  exact h

end Lex.TortureByLot
