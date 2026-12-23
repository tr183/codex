import Lex.AveragedConvictions
import Lex.AmountDue

namespace Lex.ScarceLots

open Finset Contract FiniteLots
open Lex.LevelRange (lev)

section Many

variable {ι : Type*} [Fintype ι] {b p : ι → ℝ} {g c : ℝ}

noncomputable def levelChances (b : ι → ℝ) (g c : ℝ) (i : ι) : ℝ := max (c - b i) 0 / g

theorem level_exists [Nonempty ι] (hg : 0 < g) : ∃ c, ∑ i, levelChances b g c i = 1 := by
  obtain ⟨c, hc⟩ := AmountDue.cut_exists (q := fun _ : ι => (1 : ℝ)) (y := fun i => -b i) (fun _ => one_pos) hg.le
  refine ⟨-c, ?_⟩
  unfold levelChances
  rw [← sum_div, div_eq_one_iff_eq hg.ne', ← hc]
  unfold AmountDue.raised
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (-b i) c with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

theorem level_mem (hg : 0 < g) (h1 : ∑ i, levelChances b g c i = 1) (i : ι) : levelChances b g c i ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : ∀ i, 0 ≤ levelChances b g c i := fun i => div_nonneg (le_max_right _ _) hg.le
  exact ⟨h0 i, h1 ▸ single_le_sum (fun i _ => h0 i) (mem_univ i)⟩

omit [Fintype ι] in
theorem level_eq (hg : 0 < g) (i : ι) : b i + levelChances b g c i * g = max (b i) c := by
  unfold levelChances
  rw [div_mul_cancel₀ _ hg.ne']
  rcases le_total (b i) c with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

theorem leveling_sup (hg : 0 < g) (h1 : ∑ i, levelChances b g c i = 1) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hne : p ≠ levelChances b g c) :
    Sup univ (fun _ => 1) (fun i => b i + levelChances b g c i * g) (fun i => b i + p i * g) := by
  have hx : ∀ i, b i ≤ b i + p i * g := fun i => by nlinarith [mul_nonneg (hp0 i) hg.le]
  have htot : ∑ i, (b i + p i * g) = ∑ i, max (b i) c := by
    rw [← sum_congr rfl fun i _ => level_eq (b := b) (c := c) hg i, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hp1, h1]
  simp only [level_eq hg]
  rw [sup_iff_caps]
  simp only [one_mul]
  have key : ∀ (z : ι → ℝ) k, ∑ i, min (z i) k = ∑ i, z i - ∑ i, max (z i - k) 0 := fun z k => by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (z i) k with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  refine ⟨fun k => ?_, c, ?_⟩
  · rcases le_total k c with hk | hk
    · exact sum_le_sum fun i _ => by rw [min_eq_right (hk.trans (le_max_right (b i) c))]; exact min_le_right _ _
    · rw [key, key, htot]
      refine sub_le_sub_left (sum_le_sum fun i _ => ?_) _
      refine max_le ?_ (le_max_right _ _)
      rcases le_total (b i) c with h | h
      · rw [max_eq_right h]; exact (by linarith : c - k ≤ 0).trans (le_max_right _ _)
      · rw [max_eq_left h]; exact (by linarith [hx i] : b i - k ≤ b i + p i * g - k).trans (le_max_left _ _)
  · refine sum_lt_sum (fun i _ => by rw [min_eq_right (le_max_right (b i) c)]; exact min_le_right _ _) ?_
    by_contra hc
    push Not at hc

    have h2 : ∀ i, max (b i) c ≤ b i + p i * g := fun i => by
      have := hc i (mem_univ i)
      rw [min_eq_right (le_max_right (b i) c)] at this
      exact max_le (hx i) (this.trans (min_le_left _ _))
    have h3 := (sum_eq_sum_iff_of_le fun i _ => h2 i).1 htot.symm
    refine hne (funext fun i => ?_)
    have h4 := h3 i (mem_univ i)
    rw [← level_eq (b := b) (c := c) hg i] at h4
    exact (mul_right_cancel₀ hg.ne' (by linarith : levelChances b g c i * g = p i * g)).symm

variable {W : World} {C : Contract W} {cap : W.Being → Prop} {law : (ι → ℝ) → C.Law}

theorem leveling_alone (hg : 0 < g) (h1 : ∑ i, levelChances b g c i = 1)
    (hL : ∀ p p', OnLots C (C.apgProfile cap (C.welfare (law p))) (C.apgProfile cap (C.welfare (law p'))) univ (fun _ => 1)
      (fun i => b i + p i * g) (fun i => b i + p' i * g))
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    (∀ p', (∀ i, 0 ≤ p' i) → ∑ i, p' i = 1 → ¬ C.SuperiorAPG cap (law p') (law p)) ↔ p = levelChances b g c := by
  constructor
  · intro h
    by_contra hne
    exact h _ (fun i => (level_mem hg h1 i).1) h1 ((superiorP_iff (hL _ _)).2 (leveling_sup hg h1 hp0 hp1 hne))
  · rintro rfl p' h0 h1' hs
    have hs' := (superiorP_iff (hL _ _)).1 hs
    by_cases he : p' = levelChances b g c
    · rw [he] at hs'; exact not_sup_self hs'
    · exact (leveling_sup hg h1 h0 h1' he).not_symm hs'

end Many

section Two

variable {b d g p q : ℝ}

noncomputable def pair (b d g p : ℝ) : Fin 2 → ℝ := ![b + p * g, b + d + (1 - p) * g]

noncomputable def toLower (d g : ℝ) : ℝ := min 1 (1 / 2 + d / (2 * g))

theorem toLower_of_ge (hg : 0 < g) (h : g ≤ d) : toLower d g = 1 := by
  refine min_eq_left ?_
  have : 1 / 2 ≤ d / (2 * g) := by rw [div_le_div_iff₀ two_pos (by linarith)]; linarith
  linarith

theorem toLower_of_le (hg : 0 < g) (h : d ≤ g) : toLower d g = 1 / 2 + d / (2 * g) := by
  refine min_eq_right ?_
  have : d / (2 * g) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  linarith

theorem closer_sup (hg : 0 < g) (h : p < q) (hq : 2 * q * g ≤ d + g) : Sup univ (fun _ => 1) (pair b d g q) (pair b d g p) := by
  refine AmountDue.sup_of_separated (m := b + q * g) (fun _ _ => zero_le_one) (fun i _ hi => ?_) (fun i _ hi => ?_) ?_
    ⟨0, mem_univ _, one_pos, ?_⟩
  · fin_cases i
    · exact le_rfl
    · show b + q * g ≤ b + d + (1 - q) * g; linarith
  · fin_cases i
    · exact le_rfl
    · have : b + d + (1 - p) * g < b + d + (1 - q) * g := hi
      nlinarith
  · simp only [one_mul, Fin.sum_univ_two]
    show b + p * g + (b + d + (1 - p) * g) ≤ b + q * g + (b + d + (1 - q) * g); linarith
  · show b + p * g < b + q * g; nlinarith

theorem past_sup (hg : 0 < g) (h : q < p) (hq : d + g ≤ 2 * q * g) : Sup univ (fun _ => 1) (pair b d g q) (pair b d g p) := by
  refine AmountDue.sup_of_separated (m := b + q * g) (fun _ _ => zero_le_one) (fun i _ hi => ?_) (fun i _ hi => ?_) ?_
    ⟨1, mem_univ _, one_pos, ?_⟩
  · fin_cases i
    · exact le_rfl
    · have : b + d + (1 - q) * g < b + d + (1 - p) * g := hi
      nlinarith
  · fin_cases i
    · exact le_rfl
    · show b + d + (1 - q) * g ≤ b + q * g; linarith
  · simp only [one_mul, Fin.sum_univ_two]
    show b + p * g + (b + d + (1 - p) * g) ≤ b + q * g + (b + d + (1 - q) * g); linarith
  · show b + d + (1 - p) * g < b + d + (1 - q) * g; nlinarith

theorem two_sup (hg : 0 < g) (hp : p ≤ 1) (hne : p ≠ toLower d g) :
    Sup univ (fun _ => 1) (pair b d g (toLower d g)) (pair b d g p) := by
  have e : 2 * (1 / 2 + d / (2 * g)) * g = d + g := by field_simp; ring
  rcases lt_or_gt_of_ne hne with h | h
  · refine closer_sup hg h ?_
    rw [← e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two) hg.le
  · refine past_sup hg h ?_
    have h1 : toLower d g = 1 / 2 + d / (2 * g) := by
      unfold toLower at h ⊢
      rcases le_total 1 (1 / 2 + d / (2 * g)) with h2 | h2
      · rw [min_eq_left h2] at h; exact absurd h (not_lt.2 hp)
      · exact min_eq_right h2
    rw [h1, e]

theorem even_iff (hg : 0 < g) (hd : 0 ≤ d) : Sup univ (fun _ => 1) (pair b d g (1 / 2)) (pair b d g 1) ↔ d < g / 2 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨k, hk⟩ := (sup_iff_caps.1 h).2
    have h1 := weak_iff_caps.1 h.1 (min (b + g) (b + d))
    simp only [one_mul, Fin.sum_univ_two] at h1 hk
    have hk' : min (b + 1 * g) k + min (b + d + (1 - 1) * g) k < min (b + 1 / 2 * g) k + min (b + d + (1 - 1 / 2) * g) k := hk

    have h3 : b + 1 / 2 * g ≤ b + d := by linarith
    rcases min_cases (b + 1 * g) k with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases min_cases (b + d + (1 - 1) * g) k with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
      rcases min_cases (b + 1 / 2 * g) k with ⟨e3, f3⟩ | ⟨e3, f3⟩ <;>
      rcases min_cases (b + d + (1 - 1 / 2) * g) k with ⟨e4, f4⟩ | ⟨e4, f4⟩ <;> rw [e1, e2, e3, e4] at hk' <;> linarith
  · intro h
    refine sup_iff_caps.2 ⟨fun k => ?_, b + g / 2, ?_⟩
    · simp only [one_mul, Fin.sum_univ_two]
      show min (b + 1 * g) k + min (b + d + (1 - 1) * g) k ≤ min (b + 1 / 2 * g) k + min (b + d + (1 - 1 / 2) * g) k
      rcases min_cases (b + 1 * g) k with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases min_cases (b + d + (1 - 1) * g) k with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
        rcases min_cases (b + 1 / 2 * g) k with ⟨e3, f3⟩ | ⟨e3, f3⟩ <;>
        rcases min_cases (b + d + (1 - 1 / 2) * g) k with ⟨e4, f4⟩ | ⟨e4, f4⟩ <;> rw [e1, e2, e3, e4] <;> linarith
    · simp only [one_mul, Fin.sum_univ_two]
      show min (b + 1 * g) (b + g / 2) + min (b + d + (1 - 1) * g) (b + g / 2) <
        min (b + 1 / 2 * g) (b + g / 2) + min (b + d + (1 - 1 / 2) * g) (b + g / 2)
      rw [min_eq_right (by linarith), min_eq_left (by linarith), min_eq_left (by linarith), min_eq_right (by linarith)]
      linarith

theorem expost_weak {φ : ℝ → ℝ} (hφ : Chooser φ) (hg : 0 ≤ g) (hd : 0 ≤ d) (hp : p ≤ 1) :
    p * (φ (b + g) + φ (b + d)) + (1 - p) * (φ b + φ (b + d + g)) ≤ φ (b + g) + φ (b + d) := by
  have h : φ b + φ (b + d + g) ≤ φ (b + g) + φ (b + d) := by
    have h1 := (weak_iff_caps (P := univ) (w := fun _ : Fin 2 => (1 : ℝ)) (x := ![b + g, b + d]) (y := ![b, b + d + g])).2 (fun k => by
      simp only [one_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases min_cases b k with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases min_cases (b + d + g) k with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
        rcases min_cases (b + g) k with ⟨e3, f3⟩ | ⟨e3, f3⟩ <;> rcases min_cases (b + d) k with ⟨e4, f4⟩ | ⟨e4, f4⟩ <;>
        rw [e1, e2, e3, e4] <;> linarith) φ hφ
    simpa [Fin.sum_univ_two] using h1
  nlinarith

theorem unequal_iff {a h v w : ℝ} (hg : 0 < g) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w) (hgt : w * h < v * g)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (∀ p' ∈ Set.Icc (0 : ℝ) 1, ¬ Sup univ ![w, v] (lev (fun p => b + h - h * p) (fun p => a + g - g * (1 - p)) p')
      (lev (fun p => b + h - h * p) (fun p => a + g - g * (1 - p)) p)) ↔ max 0 (min 1 ((b + h - a) / (g + h))) ≤ p := by
  have hb := AveragedConvictions.bar_mem (wA := b + h) (s := h) (wV := a + g) (h := g)
  have hsh := AveragedConvictions.lots_shape (S := Set.Icc 0 1) (χA := w) (χV := v) (wA := b + h) (wV := a + g) (p := 1) (m := 1)
    hh hg hw (by linarith) subset_rfl ⟨zero_le_one, le_rfl⟩ hb (Or.inr ⟨by linarith, rfl⟩)
  rw [one_mul] at hsh
  have e : AveragedConvictions.bar (b + h) h (a + g) g = max 0 (min 1 ((b + h - a) / (g + h))) := by
    unfold AveragedConvictions.bar
    rw [show b + h - (a + g) + g = b + h - a by ring, add_comm h g]
  rw [LevelRange.menu_iff hsh hp, min_eq_right hb.2, max_eq_left hb.2, e]
  exact and_iff_left hp.2

end Two

end Lex.ScarceLots
