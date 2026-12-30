import Lex.BareAnyStart

namespace Lex.BareMinimumFirst

open Finset Contract
open Lex.SmallTable (mk)

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}

noncomputable def topUp (g r y : ℝ) : ℝ := max (g - r * y) 0

theorem level_mono {g r y z : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : y ≤ z) : y + topUp g r y ≤ z + topUp g r z := by
  unfold topUp
  have h1 : r * (z - y) ≤ 1 * (z - y) := mul_le_mul_of_nonneg_right hr1 (sub_nonneg.2 h)
  have h2 : 0 ≤ r * (z - y) := mul_nonneg hr0 (sub_nonneg.2 h)
  rcases le_total (g - r * y) 0 with h3 | h3
  · rw [max_eq_right h3]; linarith [le_max_right (g - r * z) 0]
  · rw [max_eq_left h3]; linarith [le_max_left (g - r * z) 0]

theorem lead_anti {g r D' y z : ℝ} (hr0 : 0 ≤ r) (hD : 0 ≤ D') (h : y ≤ z) :
    topUp g r z - topUp g r (z + D') ≤ topUp g r y - topUp g r (y + D') := by
  unfold topUp
  have h1 : 0 ≤ r * (z - y) := mul_nonneg hr0 (sub_nonneg.2 h)
  have h2 : 0 ≤ r * D' := mul_nonneg hr0 hD
  rcases le_total (g - r * (z + D')) 0 with h3 | h3
  · rw [max_eq_right h3]
    rcases le_total (g - r * (y + D')) 0 with h4 | h4
    · rw [max_eq_right h4]; linarith [max_le_max_right 0 (show g - r * z ≤ g - r * y by linarith)]
    · rw [max_eq_left h4, max_eq_left (show (0 : ℝ) ≤ g - r * y by linarith)]
      rcases le_total (g - r * z) 0 with h5 | h5
      · rw [max_eq_right h5]; linarith
      · rw [max_eq_left h5]; linarith
  · rw [max_eq_left h3, max_eq_left (show (0 : ℝ) ≤ g - r * z by linarith), max_eq_left (show (0 : ℝ) ≤ g - r * y by linarith),
      max_eq_left (show (0 : ℝ) ≤ g - r * (y + D') by linarith)]
    linarith

theorem minimum_first {g r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {y : C.State → W.Being → ℝ} {D D' : C.State → ℝ} (hD : ∀ s, 0 ≤ D' s)
    (h' : ∀ s, ∀ b ∈ G, C.welfare l' s b = y s b + topUp g r (y s b) + D s) (h : ∀ s, ∀ b ∈ G, C.welfare l s b = y s b + D' s + topUp g r (y s b + D' s))
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hm : ∀ s, ∑ b ∈ G, C.chance b * C.welfare l s b ≤ ∑ b ∈ G, C.chance b * C.welfare l' s b) (hs : ∃ s, ∃ b ∈ G, C.welfare l s b < C.welfare l' s b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  classical
  have key : ∀ s, ∀ a ∈ G, ∀ b ∈ G, C.welfare l s a < C.welfare l' s a → C.welfare l' s b < C.welfare l s b → C.welfare l' s a ≤ C.welfare l' s b := fun s a ha b hb h1 h2 => by
    rw [h s a ha, h' s a ha] at h1
    rw [h s b hb, h' s b hb] at h2
    have hy : y s a ≤ y s b := by
      by_contra hn
      linarith [lead_anti (g := g) hr0 (hD s) (not_le.1 hn).le]
    rw [h' s a ha, h' s b hb]
    linarith [level_mono (g := g) hr0 hr1 hy]
  obtain ⟨s, a, ha, h1⟩ := hs
  exact BareAnyStart.division_any_start hout (fun s a ha b hb h1 h2 => ⟨h1.le.trans (key s a ha b hb h1 h2), (key s a ha b hb h1 h2).trans h2.le⟩) hm
    (Or.inr ⟨s, a, ha, h1, fun b hb h2 => h1.trans_le (key s a ha b hb h1 h2)⟩)

noncomputable def wM : Bool → Fin 3 → Fin 5 → ℝ := fun l _ b => if b = 0 then (if l then 110 else 100) else if b = 1 then (if l then 210 else 220) else 50

theorem numbers : (mk wM).Superior true false ∧ ¬ (mk wM).Justified false ∧ (10 + topUp 100 1 0) + (10 + topUp 100 1 200) = 120 ∧ (20 + topUp 100 1 20) + (20 + topUp 100 1 220) = 120 := by
  have t0 : topUp 100 1 0 = 100 := by norm_num [topUp]
  have t1 : topUp 100 1 200 = 0 := by norm_num [topUp]
  have t2 : topUp 100 1 20 = 80 := by norm_num [topUp]
  have t3 : topUp 100 1 220 = 0 := by norm_num [topUp]
  have r := minimum_first (C := mk wM) (G := ({0, 1} : Finset (Fin 5))) (l := false) (l' := true) (g := 100) (r := 1) zero_le_one le_rfl
    (y := fun _ b => if b = (0 : Fin 5) then 0 else 200) (D := fun _ => 10) (D' := fun _ => 20) (fun _ => by norm_num)
    (fun s b hb => by
      show wM true s b = _
      fin_cases hb <;> norm_num [wM, topUp])
    (fun s b hb => by
      show wM false s b = _
      fin_cases hb <;> norm_num [wM, topUp])
    (fun s b hb => by
      show wM false s b ≤ wM true s b
      fin_cases b <;> first | (exact absurd (by decide) hb) | norm_num [wM])
    (fun s => by
      show ∑ b ∈ ({0, 1} : Finset (Fin 5)), (1 : ℝ) * wM false s b ≤ ∑ b ∈ ({0, 1} : Finset (Fin 5)), (1 : ℝ) * wM true s b
      rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      norm_num [wM])
    ⟨(0 : Fin 3), (0 : Fin 5), by decide, by
      show wM false 0 0 < wM true 0 0
      norm_num [wM]⟩
  exact ⟨r.1, r.2 (Set.mem_univ _), by rw [t0, t1]; norm_num, by rw [t2, t3]; norm_num⟩

end Lex.BareMinimumFirst
