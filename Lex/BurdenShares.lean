import Lex.LevelBetween

namespace Lex.BurdenShares

open Finset FiniteLots Contract LevelBetween

variable {M : Set ℝ} {H P : ℝ → ℝ} {n θ x x' : ℝ}

def shares (n : ℝ) : Fin 2 → ℝ := ![1, n]

noncomputable def minus (θ : ℝ) (H P : ℝ → ℝ) (x : ℝ) : Fin 2 → ℝ := ![-max (θ - H x) 0, -max (θ - P x) 0]

def Fails (M : Set ℝ) (H P : ℝ → ℝ) (n θ x : ℝ) : Prop := ∃ x' ∈ M, Sup univ (shares n) (minus θ H P x') (minus θ H P x)

private theorem minus_eq (x : ℝ) : minus θ H P x = ![min (H x) θ - θ, min (P x) θ - θ] := by
  have e : ∀ a : ℝ, -max (θ - a) 0 = min a θ - θ := fun a => by
    rcases le_total a θ with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  simp only [minus, e]

variable (hn : 0 < n) (hH : StrictAntiOn H M) (hP : StrictMonoOn P M) (low : ∀ x ∈ M, H x ≤ P x)
include hn hH hP low

theorem fails_iff (hx : x ∈ M) :
    Fails M H P n θ x ↔ H x < θ ∧ ∃ x' ∈ M, x' < x ∧ min (H x) θ + n * min (P x) θ ≤ min (H x') θ + n * min (P x') θ := by
  simp only [Fails, minus_eq]
  constructor
  · rintro ⟨x', hx', hs⟩
    have hlt : H x < θ := by
      by_contra hge
      obtain ⟨φ, hφ, h⟩ := hs.2
      simp only [shares, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, min_eq_right (not_lt.1 hge), min_eq_right ((not_lt.1 hge).trans (low x hx))] at h
      have h1 := hφ.1 (show min (H x') θ - θ ≤ θ - θ by linarith [min_le_right (H x') θ])
      have h2 := hφ.1 (show min (P x') θ - θ ≤ θ - θ by linarith [min_le_right (P x') θ])
      nlinarith
    refine ⟨hlt, x', hx', ?_, ?_⟩
    · rcases lt_trichotomy x' x with h | rfl | h
      · exact h
      · exact absurd hs not_sup_self
      · exfalso
        have h1 := hH hx hx' h
        have := weak_iff_caps.1 hs.1 (H x - θ)
        simp only [shares, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
        rw [min_eq_left hlt.le, min_self, min_eq_right (show H x - θ ≤ min (P x) θ - θ by linarith [le_min (low x hx) hlt.le]),
          min_eq_left (show min (H x') θ - θ ≤ H x - θ by linarith [min_le_left (H x') θ])] at this
        nlinarith [min_le_left (H x') θ, min_le_right (min (P x') θ - θ) (H x - θ)]
    · have := hs.1.mean
      simp only [shares, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linarith
  · rintro ⟨hlt, x', hx', h, tot⟩
    refine ⟨x', hx', sup_of_level (K := min (P x') θ - θ) (j := 0) (fun i _ => ?_) (fun i _ => ?_) ?_ (mem_univ 0) one_pos ?_⟩
    · fin_cases i
      · exact zero_le_one
      · exact hn.le
    · fin_cases i
      · refine Or.inl ⟨?_, ?_⟩
        · show min (H x) θ - θ ≤ min (H x') θ - θ
          linarith [min_le_min_right θ (hH hx' hx h).le]
        · show min (H x') θ - θ ≤ min (P x') θ - θ
          linarith [min_le_min_right θ (low x' hx')]
      · refine Or.inr ⟨le_rfl, ?_⟩
        show min (P x') θ - θ ≤ min (P x) θ - θ
        linarith [min_le_min_right θ (hP hx' hx h).le]
    · simp only [shares, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    · show min (H x) θ - θ < min (H x') θ - θ
      rw [min_eq_left hlt.le]
      linarith [lt_min (hH hx' hx h) hlt]

theorem fails_of_above (hx : x ∈ M) (hlt : H x < θ) (hx' : x' ∈ M) (h : x' < x) (above : θ ≤ P x') : Fails M H P n θ x := by
  refine (fails_iff hn hH hP low hx).2 ⟨hlt, x', hx', h, ?_⟩
  rw [min_eq_right above, min_eq_right (above.trans (hP hx' hx h).le)]
  linarith [min_le_min_right θ (hH hx' hx h).le]

theorem both_below (tot : StrictMonoOn (fun x => H x + n * P x) M) (hx : x ∈ M) (below : P x ≤ θ) : ¬ Fails M H P n θ x := by
  rw [fails_iff hn hH hP low hx]
  rintro ⟨-, x', hx', h, hs⟩
  have h1 : P x' ≤ θ := (hP hx' hx h).le.trans below
  rw [min_eq_left below, min_eq_left ((low x hx).trans below), min_eq_left h1, min_eq_left ((low x' hx').trans h1)] at hs
  exact absurd hs (not_le.2 (tot hx' hx h))

theorem nearest (hx : x ∈ M) (least : ∀ x' ∈ M, x ≤ x') : ¬ Fails M H P n θ x ∧ ∀ x' ∈ M, min (H x') (P x') ≤ min (H x) (P x) := by
  refine ⟨fun h => ?_, fun x' hx' => ?_⟩
  · obtain ⟨-, x', hx', h, -⟩ := (fails_iff hn hH hP low hx).1 h
    exact absurd (least x' hx') (not_le.2 h)
  · rw [min_eq_left (low x hx), min_eq_left (low x' hx')]
    exact hH.antitoneOn hx hx' (least x' hx')

omit hn hH hP low in

theorem linear {h p B lam : ℝ} (hn : 0 < n) (hl : 1 < lam) :
    let H := fun x : ℝ => h - x
    let P := fun x : ℝ => p - lam * (B - x) / n
    let M := {x : ℝ | 0 ≤ x ∧ x ≤ B ∧ H x ≤ P x}
    StrictAntiOn H M ∧ StrictMonoOn P M ∧ (∀ x ∈ M, H x ≤ P x) ∧ StrictMonoOn (fun x => H x + n * P x) M := by
  refine ⟨fun a _ b _ hab => ?_, fun a _ b _ hab => ?_, fun x hx => hx.2.2, fun a _ b _ hab => ?_⟩
  · show h - b < h - a
    linarith
  · show p - lam * (B - a) / n < p - lam * (B - b) / n
    linarith [div_lt_div_of_pos_right (show lam * (B - b) < lam * (B - a) by nlinarith) hn]
  · show h - a + n * (p - lam * (B - a) / n) < h - b + n * (p - lam * (B - b) / n)
    have e : ∀ x, n * (p - lam * (B - x) / n) = n * p - lam * (B - x) := fun x => by field_simp
    rw [e, e]; nlinarith

omit hn hH hP low in

example : Fails {x : ℝ | 0 ≤ x ∧ x ≤ 8 ∧ 10 - x ≤ 9 - 2 * (8 - x) / 2} (fun x => 10 - x) (fun x => 9 - 2 * (8 - x) / 2) 2 6 (11 / 2) ∧
    ¬ Fails {x : ℝ | 0 ≤ x ∧ x ≤ 8 ∧ 10 - x ≤ 9 - 2 * (8 - x) / 2} (fun x => 10 - x) (fun x => 9 - 2 * (8 - x) / 2) 2 6 (9 / 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := linear (n := 2) (h := 10) (p := 9) (B := 8) (lam := 2) two_pos one_lt_two
  exact ⟨fails_of_above two_pos h1 h2 h3 (x' := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    (nearest two_pos h1 h2 h3 (by norm_num) fun x hx => by have := hx.2.2; simp only at this; linarith).1⟩

end Lex.BurdenShares
