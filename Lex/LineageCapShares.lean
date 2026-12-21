import Lex.LineageCapConvex

namespace Lex.LineageCapShares

open Finset Lex.LineageCap

lemma maj2 {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) {p q r s : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hqs : q ≤ s)
    (hsum : q + r = p + s) : f q + f r ≤ f p + f s := by
  rcases eq_or_lt_of_le (hpq.trans hqs) with hps | hps
  · subst hps
    have hq : q = p := le_antisymm hqs hpq
    have hr : r = p := by linarith
    rw [hq, hr]
  have hD : 0 < s - p := by linarith
  have hD0 : s - p ≠ 0 := hD.ne'
  have mp : p ∈ Set.Ici (0 : ℝ) := hp
  have ms : s ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by linarith)
  have c1 := hf.2 mp ms (div_nonneg (by linarith) hD.le) (div_nonneg (by linarith) hD.le)
    (show (s - q) / (s - p) + (q - p) / (s - p) = 1 by rw [← add_div, div_eq_one_iff_eq hD0]; ring)
  have e1 : ((s - q) / (s - p)) • p + ((q - p) / (s - p)) • s = q := by
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD0]; ring
  rw [e1] at c1
  have c2 := hf.2 mp ms (div_nonneg (by linarith) hD.le) (div_nonneg (by linarith) hD.le)
    (show (q - p) / (s - p) + (s - q) / (s - p) = 1 by rw [← add_div, div_eq_one_iff_eq hD0]; ring)
  have e2 : ((q - p) / (s - p)) • p + ((s - q) / (s - p)) • s = r := by
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD0, show r = p + s - q by linarith]; ring
  rw [e2] at c2
  simp only [smul_eq_mul] at c1 c2
  have hsum1 : (s - q) / (s - p) + (q - p) / (s - p) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hD0]; ring
  have e : (s - q) / (s - p) * f p + (q - p) / (s - p) * f s + ((q - p) / (s - p) * f p + (s - q) / (s - p) * f s) =
      ((s - q) / (s - p) + (q - p) / (s - p)) * (f p + f s) := by ring
  rw [hsum1, one_mul] at e
  linarith

lemma incr_shift {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) {u u' h : ℝ} (hu : 0 ≤ u) (huu : u ≤ u')
    (hh : 0 ≤ h) : f (u + h) - f u ≤ f (u' + h) - f u' := by
  have := maj2 hf hu huu (by linarith : u' ≤ u' + h) (show u' + (u + h) = u + (u' + h) by ring)
  linarith

theorem incr_mono {H : ℝ → ℝ} (hm : MonotoneOn H (Set.Ici 0)) (hc : ConvexOn ℝ (Set.Ici 0) H) {a b s t : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hs : 0 ≤ s) (hst : s ≤ t) :
    H (s * b) - H (s * a) ≤ H (t * b) - H (t * a) := by
  have h0 : 0 ≤ s * (b - a) := mul_nonneg hs (by linarith)
  have h1 := incr_shift hc (mul_nonneg hs ha) (mul_le_mul_of_nonneg_right hst ha) h0
  have e : s * a + s * (b - a) = s * b := by ring
  rw [e] at h1
  have h2 : H (t * a + s * (b - a)) ≤ H (t * b) :=
    hm (Set.mem_Ici.2 (by nlinarith)) (Set.mem_Ici.2 (by nlinarith)) (by nlinarith)
  linarith

lemma cappedN {n : ℕ} {w x y : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (hy : ∀ i j, i ≤ j → y j ≤ y i)
    (hd : ∀ i j, i ≤ j → y i - x i ≤ y j - x j) (hmean : 0 ≤ ∑ j ∈ range n, w j * (y j - x j)) (c : ℝ) :
    ∑ j ∈ range n, w j * min (x j) c ≤ ∑ j ∈ range n, w j * min (y j) c := by
  classical

  have term : ∀ j, w j * min (x j) c + (if y j < c then w j * (y j - x j) else 0) ≤ w j * min (y j) c := by
    intro j
    split_ifs with h
    · rw [min_eq_left h.le]
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left (x j) c) (hw j)]
    · rw [min_eq_right (not_lt.1 h), add_zero]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw j)

  have key : 0 ≤ ∑ j ∈ range n, (if y j < c then w j * (y j - x j) else 0) := by
    rw [← sum_filter]
    by_cases hneg : ∃ j₀ ∈ (range n).filter (fun j => y j < c), y j₀ - x j₀ < 0
    · obtain ⟨j₀, hj₀, hj₀neg⟩ := hneg
      have hsplit := sum_filter_add_sum_filter_not (range n) (fun j => y j < c) (fun j => w j * (y j - x j))
      have hrest : ∑ j ∈ (range n).filter (fun j => ¬ y j < c), w j * (y j - x j) ≤ 0 := by
        refine sum_nonpos fun j hj => ?_
        have hjc : ¬ y j < c := (mem_filter.1 hj).2
        have hj0c : y j₀ < c := (mem_filter.1 hj₀).2
        have hlt : j < j₀ := by
          by_contra hge
          exact hjc ((hy j₀ j (not_lt.1 hge)).trans_lt hj0c)
        exact mul_nonpos_of_nonneg_of_nonpos (hw j) ((hd j j₀ hlt.le).trans hj₀neg.le)
      linarith
    · simp only [not_exists, not_and, not_lt] at hneg
      exact sum_nonneg fun j hj => mul_nonneg (hw j) (hneg j hj)
  have := sum_le_sum fun j (_ : j ∈ range n) => term j
  rw [sum_add_distrib] at this
  linarith

theorem chooserN {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℕ} {w x y : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hy : ∀ i j, i ≤ j → y j ≤ y i) (hd : ∀ i j, i ≤ j → y i - x i ≤ y j - x j)
    (hmean : ∑ j ∈ range n, w j * x j ≤ ∑ j ∈ range n, w j * y j) :
    ∑ j ∈ range n, w j * φ (x j) ≤ ∑ j ∈ range n, w j * φ (y j) := by
  have hmean' : 0 ≤ ∑ j ∈ range n, w j * (y j - x j) := by
    simp only [mul_sub, sum_sub_distrib]; linarith
  have hS : ∀ c, OrdinalSuffering.shortfall (range n) w y c ≤ OrdinalSuffering.shortfall (range n) w x c := by
    intro c
    have h1 := OrdinalSuffering.sum_min_eq (P := range n) (w := w) y c
    have h2 := OrdinalSuffering.sum_min_eq (P := range n) (w := w) x c
    have := cappedN hw hy hd hmean' c
    linarith
  exact (OrdinalSuffering.shortfall_iff (P := range n) (w := w)).1 hS φ ⟨hφ.1, hφ.2⟩

noncomputable def valS (φ : ℝ → ℝ) (n : ℕ) (π s : ℕ → ℝ) (G : ℝ) (H : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∑ j ∈ range n, π j * φ (G - H (s j * σ))

theorem aggregate_down_shares {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℕ} {π s : ℕ → ℝ} {G₁ G₂ σ₁ σ₂ : ℝ}
    {H : ℝ → ℝ} (hπ : ∀ j, 0 ≤ π j) (hs0 : ∀ j, 0 ≤ s j) (hs : Monotone s) (hm : MonotoneOn H (Set.Ici 0))
    (hc : ConvexOn ℝ (Set.Ici 0) H) (hσ0 : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂)
    (hmean : valS id n π s G₂ H σ₂ ≤ valS id n π s G₁ H σ₁) :
    valS φ n π s G₂ H σ₂ ≤ valS φ n π s G₁ H σ₁ := by
  have hy : ∀ i j, i ≤ j → G₁ - H (s j * σ₁) ≤ G₁ - H (s i * σ₁) := by
    intro i j hij
    have := hm (Set.mem_Ici.2 (mul_nonneg (hs0 i) hσ0)) (Set.mem_Ici.2 (mul_nonneg (hs0 j) hσ0))
      (mul_le_mul_of_nonneg_right (hs hij) hσ0)
    linarith
  have hd : ∀ i j, i ≤ j → (G₁ - H (s i * σ₁)) - (G₂ - H (s i * σ₂)) ≤
      (G₁ - H (s j * σ₁)) - (G₂ - H (s j * σ₂)) := by
    intro i j hij
    have := incr_mono hm hc hσ0 hσ (hs0 i) (hs hij)
    linarith
  exact chooserN hφ hπ hy hd hmean

theorem aggregate_down_k {φ : ℝ → ℝ} (hφ : Chooser φ) {k : ℕ} (hk : 0 < k) {π : ℕ → ℝ} {G₁ G₂ σ₁ σ₂ : ℝ}
    {H : ℝ → ℝ} (hπ : ∀ j, 0 ≤ π j) (hm : MonotoneOn H (Set.Ici 0)) (hc : ConvexOn ℝ (Set.Ici 0) H)
    (hσ0 : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂)
    (hmean : valS id (k + 1) π (fun j => (j : ℝ) / k) G₂ H σ₂ ≤ valS id (k + 1) π (fun j => (j : ℝ) / k) G₁ H σ₁) :
    valS φ (k + 1) π (fun j => (j : ℝ) / k) G₂ H σ₂ ≤ valS φ (k + 1) π (fun j => (j : ℝ) / k) G₁ H σ₁ := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  refine aggregate_down_shares hφ hπ (fun j => div_nonneg (Nat.cast_nonneg j) hk'.le) (fun i j hij => ?_) hm hc
    hσ0 hσ hmean
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 hij) hk'.le

theorem valS_two (φ : ℝ → ℝ) (p q G : ℝ) (H : ℝ → ℝ) (σ : ℝ) :
    valS φ 3 (fun j => if j = 0 then 1 - 2 * p + q else if j = 1 then 2 * (p - q) else q) (fun j => (j : ℝ) / 2) G H σ =
      LineageCapConvex.valH φ p q G H σ := by
  simp only [valS, LineageCapConvex.valH, sum_range_succ, sum_range_zero]
  norm_num
  ring_nf

theorem convex_flat_forces_const {H : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hHm : Monotone H)
    (hc : H ((a + b) / 2) ≤ (H a + H b) / 2) (heq : H ((a + b) / 2) = H b) : H a = H ((a + b) / 2) :=
  le_antisymm (hHm (by linarith)) (by linarith)

theorem convex_flat_forces_const' {H : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hHm : Monotone H)
    (hc : ConvexOn ℝ Set.univ H) (heq : H ((a + b) / 2) = H b) : H a = H ((a + b) / 2) := by
  have h := hc.2 (Set.mem_univ a) (Set.mem_univ b) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
  rw [e] at h
  exact convex_flat_forces_const hab hHm (by linarith) heq

end Lex.LineageCapShares
