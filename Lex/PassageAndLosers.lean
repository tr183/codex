import Lex.FiniteLots

namespace Lex.PassageAndLosers

open Finset FiniteLots Contract

variable {G L lam θ q₀ q ℓ g n : ℝ}

theorem losers_lose (hL : 0 < L) (gain : L < G) (gap : G ≤ lam * L) (hθ : 0 ≤ θ) (hq : 0 < q)
    (more : q₀ * (G - L) < q * (G - L - (lam - 1) * θ * L)) : q₀ * L < q * ((1 - θ) * L) := by
  have h1 : 0 < G - L := by linarith
  have h2 : θ * (G - L) ≤ (lam - 1) * θ * L := by nlinarith
  have h3 : q₀ * (G - L) < q * (1 - θ) * (G - L) := by nlinarith [mul_le_mul_of_nonneg_left h2 hq.le]
  have h4 := lt_of_mul_lt_mul_right h3 h1.le
  nlinarith

def cases' (q₀ q : ℝ) : Fin 3 → ℝ := ![q₀, q - q₀, 1 - q]

def wt (n q₀ q : ℝ) : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim (cases' q₀ q) fun i => n * cases' q₀ q i

noncomputable def without (ℓ g G L n : ℝ) : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim ![ℓ - L, ℓ, ℓ] ![g + G / n, g, g]

noncomputable def paid (ℓ g G L lam θ n : ℝ) : Fin 3 ⊕ Fin 3 → ℝ :=
  Sum.elim ![ℓ - (1 - θ) * L, ℓ - (1 - θ) * L, ℓ] ![g + (G - lam * θ * L) / n, g + (G - lam * θ * L) / n, g]

theorem splits (hn : 0 < n) (hL : 0 < L) (gain : L < G) (gap : G ≤ lam * L) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (h0 : 0 ≤ q₀) (hq : q₀ ≤ q)
    (more : q₀ * (G - L) < q * (G - L - (lam - 1) * θ * L)) (low : ℓ ≤ g) :
    ¬ Weak univ (wt n q₀ q) (without ℓ g G L n) (paid ℓ g G L lam θ n) ∧ ¬ Weak univ (wt n q₀ q) (paid ℓ g G L lam θ n) (without ℓ g G L n) := by
  have hqpos : 0 < q := by
    rcases (h0.trans hq).eq_or_lt with h | h
    · rw [← h, zero_mul] at more
      have : q₀ = 0 := le_antisymm (h ▸ hq) h0
      rw [this, zero_mul] at more; exact absurd more (lt_irrefl _)
    · exact h
  constructor
  · intro h
    have := h.mean
    have e1 : n * (g + G / n) = n * g + G := by field_simp
    have e2 : n * (g + (G - lam * θ * L) / n) = n * g + (G - lam * θ * L) := by field_simp
    simp only [Fintype.sum_sum_type, wt, cases', without, paid, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    have e3 : ∀ a z : ℝ, n * a * z = a * (n * z) := fun a z => by ring
    simp only [e3, e1, e2] at this
    nlinarith
  · intro h
    have := weak_iff_caps.1 h ℓ
    have hl := losers_lose hL gain gap hθ hqpos more
    simp only [Fintype.sum_sum_type, wt, cases', without, paid, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    have hG : 0 ≤ G / n := div_nonneg (by linarith) hn.le
    rw [min_eq_left (show ℓ - L ≤ ℓ by linarith), min_eq_left (show ℓ - (1 - θ) * L ≤ ℓ by nlinarith), min_self, min_eq_right low,
      min_eq_right (show ℓ ≤ g + G / n by linarith)] at this
    have h1 := min_le_right (g + (G - lam * θ * L) / n) ℓ
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hn.le h0), mul_le_mul_of_nonneg_left h1 (mul_nonneg hn.le (sub_nonneg.2 hq))]

example : ¬ Weak univ (wt 1 (1 / 4) 1) (without 3 3 5 4 1) (paid 3 3 5 4 2 (1 / 8) 1) ∧ ¬ Weak univ (wt 1 (1 / 4) 1) (paid 3 3 5 4 2 (1 / 8) 1) (without 3 3 5 4 1) :=
  splits one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl

theorem with_others {φ : ℝ → ℝ} (hφ : Chooser φ) {l p o u E e : ℝ} (hu : 0 ≤ u) (hE : lam * u - E ≤ u) (hlp : l ≤ p - u) (he : 0 ≤ e) :
    φ l + φ p + φ o ≤ φ (l + u) + φ (p - (lam * u - E)) + φ (o + e) := by
  have h1 := (show Weak univ (fun _ : Fin 2 => (1 : ℝ)) ![l + u, p - u] ![l, p] from weak_iff_caps.2 fun k => by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rcases le_total k (p - u) with h | h
    · rw [min_eq_right h, min_eq_right (show k ≤ p by linarith)]
      linarith [min_le_min_right k (show l ≤ l + u by linarith)]
    · rw [min_eq_left h, min_eq_left (show l ≤ k by linarith)]
      rcases le_total (l + u) k with h' | h'
      · rw [min_eq_left h']; linarith [min_le_left p k]
      · rw [min_eq_right h']; linarith [min_le_right p k]) φ hφ
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h1
  linarith [hφ.1 (show p - u ≤ p - (lam * u - E) by linarith), hφ.1 (show o ≤ o + e by linarith)]

theorem paid_move {W : World} {C : Contract W} {free tie : C.Law} {b : W.Being} {a d : C.State → ℝ}
    (mover : ∀ s, C.welfare free s b = C.welfare tie s b + max (a s - lam * d s) 0) (rest : ∀ s b', b' ≠ b → C.welfare tie s b' ≤ C.welfare free s b')
    (some_gain : ∃ s, lam * d s < a s) : C.Superior free tie := by
  obtain ⟨s, hs⟩ := some_gain
  refine Contract.superior_of_paretoBetter ⟨fun s b' => ?_, s, b, ?_⟩
  · by_cases h : b' = b
    · rw [h, mover]; linarith [le_max_right (a s - lam * d s) 0]
    · exact rest s b' h
  · rw [mover]; linarith [le_max_left (a s - lam * d s) 0]

end Lex.PassageAndLosers
