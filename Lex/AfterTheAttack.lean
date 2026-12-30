import Lex.ForceFormula

namespace Lex.AfterTheAttack

open Finset FiniteLots Contract AttackersLoss ForceFormula

section Contract

variable {W : World} {C : Contract W} (N : NeededForce C) {l l' : C.Law}

theorem difference_same (h : ∀ s b, N.loss l s b = N.loss l' s b) (s : C.State) (b : W.Being) :
    C.welfare l s b - C.welfare l' s b = N.full l s b - N.full l' s b := by
  unfold NeededForce.full; rw [h]; ring

theorem total_same (h : ∀ s b, N.loss l s b = N.loss l' s b) (T : ℕ) :
    C.value T id l - C.value T id l' = valueP C T id (N.full l) - valueP C T id (N.full l') := by
  unfold valueP value
  simp only [← sum_sub_distrib, id, ← mul_sub]
  exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by rw [difference_same N h]

theorem needless (h : ∀ s b, N.loss l s b = N.loss l' s b) (hle : ∀ s b, N.full l s b ≤ N.full l' s b) (hlt : ∃ s b, N.full l s b < N.full l' s b) :
    C.Superior l' l :=
  superiorP_of_le (fun s b => by have := difference_same N h s b; linarith [hle s b]) (by
    obtain ⟨s, b, hb⟩ := hlt
    exact ⟨s, b, by have := difference_same N h s b; linarith⟩)

end Contract

theorem sanction_full : ¬ Sup univ (fun _ : Fin 2 => (1 : ℝ)) ![10 - 4 - 2, 7 + 5 / 2] ![10 - 4, 7] ∧ ¬ Sup univ (fun _ : Fin 2 => (1 : ℝ)) ![10 - 4, 7] ![10 - 4 - 2, 7 + 5 / 2] := by
  rw [pair_sup, pair_sup]; norm_num

theorem sanction_counted : Sup univ (fun _ : Fin 2 => (1 : ℝ)) ![10 - 2, 7 + 5 / 2] ![10, 7] := by
  rw [pair_sup]; norm_num

variable {e v m f A x y z g G : ℝ}

theorem who_nonneg (he : 0 ≤ e) (hv : 0 ≤ v) (h1 : e + v ≤ 1) (hm : 0 ≤ m) (i : Fin 4) : 0 ≤ who e v m i := by
  fin_cases i <;> simp only [who, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> linarith

theorem needless_table (he : 0 ≤ e) (hv : 0 ≤ v) (h1 : e + v ≤ 1) (hm : 0 ≤ m) (h : g < G) :
    Sup univ (who e v m) (allowed x y z g) (allowed x y (z - (G - g)) G) := by
  refine sup_of_mean (fun φ hφ => sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hφ.1 ?_) (who_nonneg he hv h1 hm i)) ?_
  · fin_cases i <;> simp only [allowed, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> linarith
  · simp only [Fin.sum_univ_four, who, allowed, Matrix.cons_val]; linarith

theorem without_needed_tie : Weak univ (who 0 0 m) (allowed x y z G) (allowed x y z g) ∧ Weak univ (who 0 0 m) (allowed x y z g) (allowed x y z G) := by
  constructor <;> intro φ _ <;> simp only [Fin.sum_univ_four, who, allowed, Matrix.cons_val] <;> linarith

theorem without_needed_mild (he : 0 ≤ e) (hv : 0 ≤ v) (h1 : e + v ≤ 1) (hm : 0 ≤ m) (hs : 0 < e + v) (h : g < G) :
    Sup univ (who e v m) (allowed x y z g) (allowed x y z G) := by
  refine sup_of_mean (fun φ hφ => sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hφ.1 ?_) (who_nonneg he hv h1 hm i)) ?_
  · fin_cases i <;> simp only [allowed, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> linarith
  · simp only [Fin.sum_univ_four, who, allowed, Matrix.cons_val]; nlinarith

noncomputable def whoFails (e v r : ℝ) : Fin 4 → ℝ := ![(1 - e) * r, e, v, 1 - e - v]

theorem graver_pair : Weak univ (whoFails e v f) ![x, y - G, y - G, z] ![x - A, y - g, y - g, z] ↔ Weak univ ![(1 - e) * f, e + v] ![x, y - G] ![x - A, y - g] := by
  refine forall₂_congr fun φ _ => ?_
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, whoFails, Matrix.cons_val]
  constructor <;> intro h <;> linarith

theorem graver_iff {r : ℝ} (hs : 0 < e + v) (he : e < 1) (hr : 0 < r) (hA : 0 < A) (h : g < G) :
    Weak univ (whoFails e v r) ![x, y - G, y - G, z] ![x - A, y - g, y - g, z] ↔
      x - A ≤ y - G ∧ (e + v) * (G - g) ≤ (1 - e) * r * (min x (y - g) - (x - A)) := by
  rw [graver_pair, trade_weak (mul_pos (sub_pos.2 he) hr) hs (by linarith) (by linarith), show y - g - (y - G) = G - g by ring]

theorem graver_no_share {r : ℝ} (hr : 0 < r) (hA : 0 < A) : Sup univ (whoFails 0 0 r) ![x, y - G, y - G, z] ![x - A, y - g, y - g, z] := by
  refine sup_of_mean (fun φ hφ => ?_) ?_
  · simp only [Fin.sum_univ_four, whoFails, Matrix.cons_val]
    linarith [mul_le_mul_of_nonneg_left (hφ.1 (show x - A ≤ x by linarith)) hr.le]
  · simp only [Fin.sum_univ_four, whoFails, Matrix.cons_val]
    linarith [mul_pos hr hA]

variable {c : ℝ}

theorem way_out_free (hc : 0 < c) : Sup univ (fun _ : Fin 2 => (1 : ℝ)) ![z, x] ![z, x - c] :=
  sup_of_le (fun _ _ => zero_le_one) (fun i _ => by fin_cases i <;> simp [hc.le]) (mem_univ 1) one_pos (by simp [hc])

theorem way_out_full (hG : 0 < G) (hc : 0 < c) : Weak univ (fun _ : Fin 2 => (1 : ℝ)) ![x, x - c] ![x - G, x] ↔ c ≤ G := by
  rw [pair_weak, min_eq_right (by linarith : x - c ≤ x), min_eq_left (by linarith : x - G ≤ x)]
  constructor
  · rintro ⟨h, -⟩; linarith
  · intro h; constructor <;> linarith

end Lex.AfterTheAttack
