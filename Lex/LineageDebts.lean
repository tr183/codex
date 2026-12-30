import Lex.Insolvency
import Lex.FiniteLots

namespace Lex.LineageDebts

open Finset FiniteLots

variable {ι : Type*} {s : Finset ι} {A L : ι → ℝ} {D : ℝ}

noncomputable def share (A D L : ℝ) : ℝ := min D (A * D / (D + L))

theorem share_eq {A L : ℝ} (hD : 0 < D) (hL : 0 ≤ L) : share A D L = if D + L ≤ A then D else A * D / (D + L) := by
  have h : 0 < D + L := by linarith
  unfold share
  split_ifs with hc
  · exact min_eq_left ((le_div_iff₀ h).2 (by nlinarith))
  · exact min_eq_right ((div_le_iff₀ h).2 (by nlinarith [not_le.1 hc]))

theorem share_nonneg {A L : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hL : 0 ≤ L) : 0 ≤ share A D L :=
  le_min hD (div_nonneg (mul_nonneg hA hD) (by linarith))

theorem shares_ge (hD : 0 < D) (hA : ∀ i ∈ s, 0 ≤ A i) (hL : ∀ i ∈ s, 0 ≤ L i) : share (∑ i ∈ s, A i) D (∑ i ∈ s, L i) ≤ min D (∑ i ∈ s, share (A i) D (L i)) := by
  refine le_min (min_le_left _ _) ?_
  have hsh : ∀ i ∈ s, 0 ≤ share (A i) D (L i) := fun i hi => share_nonneg (hA i hi) hD.le (hL i hi)
  by_cases h : ∃ i ∈ s, D ≤ A i * D / (D + L i)
  · obtain ⟨i, hi, h⟩ := h
    calc share (∑ i ∈ s, A i) D (∑ i ∈ s, L i) ≤ D := min_le_left _ _
      _ = share (A i) D (L i) := (min_eq_left h).symm
      _ ≤ _ := single_le_sum hsh hi
  · push Not at h
    refine (min_le_right _ _).trans ?_
    rw [sum_mul, sum_div]
    refine sum_le_sum fun i hi => ?_
    unfold share
    rw [min_eq_right (h i hi).le]
    exact div_le_div_of_nonneg_left (mul_nonneg (hA i hi) hD.le) (by linarith [hL i hi]) (by linarith [single_le_sum hL hi])

theorem rule_ge_undivided {A₀ L₀ : ℝ} (hD : 0 < D) (hA₀ : 0 ≤ A₀) (hL₀ : 0 ≤ L₀) (hA : ∀ i ∈ s, 0 ≤ A i) (hL : ∀ i ∈ s, 0 ≤ L i) :
    share (A₀ + ∑ i ∈ s, A i) D (L₀ + ∑ i ∈ s, L i) ≤
      share A₀ D L₀ + min (D - share A₀ D L₀) (∑ i ∈ s, share (A i) (D - share A₀ D L₀) (L i)) := by
  have hle : share A₀ D L₀ ≤ D := min_le_left _ _
  rcases hle.eq_or_lt with h | h
  · rw [h, sub_self]
    have : 0 ≤ min 0 (∑ i ∈ s, share (A i) 0 (L i)) := le_min le_rfl (sum_nonneg fun i hi => share_nonneg (hA i hi) le_rfl (hL i hi))
    linarith [min_le_left D ((A₀ + ∑ i ∈ s, A i) * D / (D + (L₀ + ∑ i ∈ s, L i))), show share (A₀ + ∑ i ∈ s, A i) D (L₀ + ∑ i ∈ s, L i) ≤ D from min_le_left _ _]
  · set D' := D - share A₀ D L₀ with hD'
    have hD'0 : 0 < D' := by linarith
    have hT : 0 < D + L₀ := by linarith
    have h0 : share A₀ D L₀ = A₀ * D / (D + L₀) := by
      unfold share at h ⊢
      rcases min_choice D (A₀ * D / (D + L₀)) with e | e
      · rw [e] at h; exact absurd h (lt_irrefl _)
      · exact e
    refine le_trans ?_ (add_le_add_right (shares_ge hD'0 hA hL) _)
    set S := ∑ i ∈ s, A i with hS
    set M := ∑ i ∈ s, L i with hM
    have hS0 : 0 ≤ S := sum_nonneg hA
    have hM0 : 0 ≤ M := sum_nonneg hL
    set a := A₀ / (D + L₀) with ha
    have ha0 : 0 ≤ a := div_nonneg hA₀ hT.le
    have hA₀' : A₀ = a * (D + L₀) := by rw [ha]; field_simp
    have hp : share A₀ D L₀ = a * D := by rw [h0, ha]; ring
    have hD'' : D' = D * (1 - a) := by rw [hD', hp]; ring
    by_cases hc : D' + M ≤ S
    · rw [show share S D' M = D' by rw [share_eq hD'0 hM0, ite_eq_left hc], hD']
      linarith [show share (A₀ + S) D (L₀ + M) ≤ D from min_le_left _ _]
    · rw [show share S D' M = S * D' / (D' + M) by rw [share_eq hD'0 hM0, ite_eq_right hc]]
      refine (min_le_right _ _).trans ?_
      have h1 : 0 < D + (L₀ + M) := by linarith
      have h2 : 0 < D' + M := by linarith
      have key : a * D + S * D' / (D' + M) - (A₀ + S) * D / (D + (L₀ + M)) = D * (a * M * (D' + M - S) + S * (1 - a) * L₀) / ((D + (L₀ + M)) * (D' + M)) := by
        rw [hA₀', hD''] at *
        field_simp; ring
      have ha1 : 0 ≤ 1 - a := by
        by_contra hn
        rw [hD''] at hD'0
        nlinarith [not_le.1 hn]
      have : 0 ≤ D * (a * M * (D' + M - S) + S * (1 - a) * L₀) / ((D + (L₀ + M)) * (D' + M)) :=
        div_nonneg (mul_nonneg hD.le (add_nonneg (mul_nonneg (mul_nonneg ha0 hM0) (by linarith [not_le.1 hc])) (mul_nonneg (mul_nonneg hS0 ha1) hL₀))) (mul_nonneg h1.le h2.le)
      rw [hp]; linarith

theorem later_ge {A L x y : ℝ} (h : x ≤ y) : min L (A - y) ≤ min L (A - x) := min_le_min_left _ (by linarith)

theorem alike_best (hs : s.Nonempty) {a l d : ℝ} {x : ι → ℝ} (hx : ∑ i ∈ s, x i = d) :
    Weak s (fun _ => 1) (fun _ => min l (a - d / #s)) (fun i => min l (a - x i)) := by
  intro φ hφ
  have hc : 0 < (#s : ℝ) := by exact_mod_cast hs.card_pos
  have hconc : ConcaveOn ℝ Set.univ fun t => φ (min l (a - t)) := by
    refine ⟨convex_univ, fun u _ v _ p q hp hq hpq => ?_⟩
    simp only [smul_eq_mul]
    refine (hφ.2.2 (Set.mem_univ (min l (a - u))) (Set.mem_univ (min l (a - v))) hp hq hpq).trans (hφ.1 ?_)
    simp only [smul_eq_mul]
    refine le_min ?_ ?_
    · have e : p * l + q * l = l := by rw [← add_mul, hpq, one_mul]
      linarith [mul_le_mul_of_nonneg_left (min_le_left l (a - u)) hp, mul_le_mul_of_nonneg_left (min_le_left l (a - v)) hq]
    · have e : p * a + q * a = a := by rw [← add_mul, hpq, one_mul]
      linarith [mul_le_mul_of_nonneg_left (min_le_right l (a - u)) hp, mul_le_mul_of_nonneg_left (min_le_right l (a - v)) hq]
  have hw : ∑ _i ∈ s, (1 / (#s : ℝ)) = 1 := by rw [sum_const, nsmul_eq_mul]; field_simp
  have := hconc.le_map_sum (t := s) (w := fun _ => 1 / (#s : ℝ)) (p := x) (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum, hx] at this
  simp only [one_mul, sum_const, nsmul_eq_mul]
  rw [show d / (#s : ℝ) = 1 / #s * d by ring]
  calc ∑ i ∈ s, φ (min l (a - x i)) = #s * (1 / #s * ∑ i ∈ s, φ (min l (a - x i))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left this hc.le

theorem fixed_beats_order {w x y : ι → ℝ} {q : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (h0 : 0 ≤ q) (h1 : q ≤ 1) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    q * ∑ i ∈ s, w i * φ (x i) + (1 - q) * ∑ i ∈ s, w i * φ (y i) ≤ ∑ i ∈ s, w i * φ (q * x i + (1 - q) * y i) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have := hφ.2.2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) h0 (by linarith : 0 ≤ 1 - q) (by ring)
  simp only [smul_eq_mul] at this
  nlinarith [mul_le_mul_of_nonneg_left this (hw i hi)]

theorem numbers : share (50 : ℝ) 80 0 = 50 ∧ share (50 : ℝ) 30 50 = 75 / 4 ∧ 50 - (75 : ℝ) / 4 = 125 / 4 ∧ share (50 : ℝ) 80 50 = 400 / 13 ∧ 50 - (400 : ℝ) / 13 = 250 / 13 ∧ share (100 : ℝ) 80 50 = 800 / 13 ∧ (800 : ℝ) / 13 < 50 + 75 / 4 := by
  unfold share; norm_num [min_def]

theorem numbers' : share (72 : ℝ) 60 60 = 36 ∧ (36 : ℝ) + 36 - 60 = 12 ∧ min (60 : ℝ) (72 - 60 / 2) = 42 ∧ min (60 : ℝ) (72 - 36) = 36 ∧ min (60 : ℝ) (72 - 24) = 48 := by
  unfold share; norm_num [min_def]

end Lex.LineageDebts
