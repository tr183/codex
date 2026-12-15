import Lex.MinChoosers

open Finset

namespace Lex.NrsDrop

open Lex.MinChoosers

variable {ι : Type*}

theorem chooser_unan_mean_le (S : Finset ι) (w X Y : ι → ℝ)
    (h : ∀ φ, Chooser φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i)) :
    ∑ i ∈ S, w i * Y i ≤ ∑ i ∈ S, w i * X i := by
  simpa using h id chooser_id

theorem chooser_unan_cases (S : Finset ι) (w X Y : ι → ℝ)
    (h : ∀ φ, Chooser φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i)) :
    ∑ i ∈ S, w i * Y i < ∑ i ∈ S, w i * X i ∨ ∑ i ∈ S, w i * Y i = ∑ i ∈ S, w i * X i :=
  lt_or_eq_of_le (chooser_unan_mean_le S w X Y h)

theorem hinge_sum {p t : ℝ} (hpt : p ≤ t) (x : ℝ) :
    x = min (max x p) t + max (x - t) 0 + min (x - p) 0 := by
  rcases le_total x p with h | h
  · rw [max_eq_right h, min_eq_left hpt, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
  · rcases le_total x t with h' | h'
    · rw [max_eq_left h, min_eq_left h', max_eq_right (by linarith), min_eq_right (by linarith)]; ring
    · rw [max_eq_left h, min_eq_right h', max_eq_left (by linarith), min_eq_right (by linarith)]; ring

theorem exists_tail_lt (S : Finset ι) (w X Y : ι → ℝ)
    (h2 : ∃ φ : ℝ → ℝ, Monotone φ ∧ ∑ i ∈ S, w i * φ (Y i) < ∑ i ∈ S, w i * φ (X i)) :
    ∃ t, tail S w Y t < tail S w X t := by
  by_contra hc
  push Not at hc
  obtain ⟨φ, hφ, hlt⟩ := h2
  have := (mono_le_iff_tail S w Y X).2 hc φ hφ
  linarith

theorem mono_sup_mean_lt (S : Finset ι) (w X Y : ι → ℝ)
    (h1 : ∀ φ : ℝ → ℝ, Monotone φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i))
    (h2 : ∃ φ : ℝ → ℝ, Monotone φ ∧ ∑ i ∈ S, w i * φ (Y i) < ∑ i ∈ S, w i * φ (X i)) :
    ∑ i ∈ S, w i * Y i < ∑ i ∈ S, w i * X i := by
  classical
  obtain ⟨t, ht⟩ := exists_tail_lt S w X Y h2
  set P := S.image X ∪ S.image Y with hP
  have hXP : ∀ i ∈ S, X i ∈ P := fun i hi => mem_union_left _ (mem_image_of_mem X hi)
  have hYP : ∀ i ∈ S, Y i ∈ P := fun i hi => mem_union_right _ (mem_image_of_mem Y hi)
  set L := P.filter (fun z => z < t) with hL
  have hLne : L.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hge : ∀ Z : ι → ℝ, (∀ i ∈ S, Z i ∈ P) → tail S w Z t = ∑ i ∈ S, w i := by
      intro Z hZ
      unfold tail
      refine sum_congr rfl fun i hi => ?_
      have hnot : ¬ Z i < t := fun hlt => by
        have hm : Z i ∈ L := by rw [hL, mem_filter]; exact ⟨hZ i hi, hlt⟩
        rw [hne] at hm
        simp at hm
      simp [ind, not_lt.1 hnot]
    rw [hge X hXP, hge Y hYP] at ht
    exact lt_irrefl _ ht
  set p := L.max' hLne with hp
  have hpL : p ∈ L := L.max'_mem hLne
  have hpt : p < t := (mem_filter.1 hpL).2
  have hclamp : ∀ z ∈ P, min (max z p) t = p + (t - p) * ind t z := by
    intro z hz
    by_cases hzt : t ≤ z
    · rw [max_eq_left (by linarith), min_eq_right hzt]
      simp [ind, hzt]
    · have hzL : z ∈ L := by rw [hL, mem_filter]; exact ⟨hz, not_le.1 hzt⟩
      have hzp : z ≤ p := L.le_max' z hzL
      rw [max_eq_right hzp, min_eq_left hpt.le]
      simp [ind, hzt]
  have hsum : ∀ Z : ι → ℝ, (∀ i ∈ S, Z i ∈ P) →
      ∑ i ∈ S, w i * Z i = p * ∑ i ∈ S, w i + (t - p) * tail S w Z t +
        ∑ i ∈ S, w i * max (Z i - t) 0 + ∑ i ∈ S, w i * min (Z i - p) 0 := by
    intro Z hZ
    have e : ∀ i ∈ S, w i * Z i =
        p * w i + (t - p) * (w i * ind t (Z i)) + w i * max (Z i - t) 0 + w i * min (Z i - p) 0 := by
      intro i hi
      have hh := hinge_sum hpt.le (Z i)
      rw [hclamp (Z i) (hZ i hi)] at hh
      linear_combination (w i) * hh
    rw [sum_congr rfl e]
    unfold tail
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  have m2 : ∑ i ∈ S, w i * max (Y i - t) 0 ≤ ∑ i ∈ S, w i * max (X i - t) 0 :=
    h1 (fun x => max (x - t) 0) (fun a b hab => max_le_max_right 0 (sub_le_sub_right hab t))
  have m3 : ∑ i ∈ S, w i * min (Y i - p) 0 ≤ ∑ i ∈ S, w i * min (X i - p) 0 :=
    h1 (fun x => min (x - p) 0) (fun a b hab => min_le_min_right 0 (sub_le_sub_right hab p))
  have htp : 0 < t - p := by linarith
  have hm := mul_lt_mul_of_pos_left ht htp
  rw [hsum X hXP, hsum Y hYP]
  linarith

theorem mono_sup_chooser_sup (S : Finset ι) (w X Y : ι → ℝ)
    (h1 : ∀ φ : ℝ → ℝ, Monotone φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i))
    (h2 : ∃ φ : ℝ → ℝ, Monotone φ ∧ ∑ i ∈ S, w i * φ (Y i) < ∑ i ∈ S, w i * φ (X i)) :
    (∀ φ, Chooser φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i)) ∧
      ∃ φ, Chooser φ ∧ ∑ i ∈ S, w i * φ (Y i) < ∑ i ∈ S, w i * φ (X i) :=
  ⟨fun φ hφ => h1 φ hφ.1, id, chooser_id, by simpa using mono_sup_mean_lt S w X Y h1 h2⟩

theorem no_mono_sup_of_mean_eq (S : Finset ι) (w X Y : ι → ℝ)
    (he : ∑ i ∈ S, w i * Y i = ∑ i ∈ S, w i * X i) :
    ¬ ((∀ φ : ℝ → ℝ, Monotone φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i)) ∧
      ∃ φ : ℝ → ℝ, Monotone φ ∧ ∑ i ∈ S, w i * φ (Y i) < ∑ i ∈ S, w i * φ (X i)) :=
  fun h => (mono_sup_mean_lt S w X Y h.1 h.2).ne he

theorem exists_mono_prefers_above (S : Finset ι) (w X Y : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) {i₀ : ι}
    (hi₀ : i₀ ∈ S) (hw₀ : 0 < w i₀) (habove : ∀ j ∈ S, X j < Y i₀) :
    ∃ φ : ℝ → ℝ, Monotone φ ∧ ∑ i ∈ S, w i * φ (X i) < ∑ i ∈ S, w i * φ (Y i) := by
  refine ⟨ind (Y i₀), ind_mono _, ?_⟩
  have h0 : ∑ i ∈ S, w i * ind (Y i₀) (X i) = 0 :=
    sum_eq_zero fun j hj => by simp [ind, not_le.2 (habove j hj)]
  have h1 : w i₀ * ind (Y i₀) (Y i₀) ≤ ∑ i ∈ S, w i * ind (Y i₀) (Y i) :=
    single_le_sum (f := fun i => w i * ind (Y i₀) (Y i))
      (fun i hi => mul_nonneg (hw i hi) (ind_nonneg _ _)) hi₀
  have h2 : ind (Y i₀) (Y i₀) = 1 := by simp [ind]
  rw [h2, mul_one] at h1
  rw [h0]
  linarith

theorem not_mono_unan_of_above (S : Finset ι) (w X Y : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) {i₀ : ι}
    (hi₀ : i₀ ∈ S) (hw₀ : 0 < w i₀) (habove : ∀ j ∈ S, X j < Y i₀) :
    ¬ ∀ φ : ℝ → ℝ, Monotone φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i) := by
  intro h
  obtain ⟨φ, hφ, hlt⟩ := exists_mono_prefers_above S w X Y hw hi₀ hw₀ habove
  exact absurd (h φ hφ) (not_le.2 hlt)

theorem transfer_examples :
    (∀ φ, Chooser φ → φ 0 + φ 2 ≤ φ 1 + φ 1) ∧ min (0 : ℝ) 1 + min 2 1 < min (1 : ℝ) 1 + min 1 1 ∧
      ind 2 1 + ind 2 1 < ind 2 0 + ind (2 : ℝ) 2 := by
  refine ⟨fun φ hφ => ?_, by norm_num, by norm_num [ind]⟩
  have := Chooser.jensen2 hφ (p := 1 / 2) (a := 0) (b := 2) (by norm_num) (by norm_num)
  norm_num at this
  linarith

end Lex.NrsDrop
