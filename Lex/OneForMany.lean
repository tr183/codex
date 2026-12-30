import Lex.UnequalPayers

namespace Lex.OneForMany

open Finset Contract UnequalPayers

variable {ι : Type*} {I J : Finset ι}

section Taking

variable {w y g : ι → ℝ} {p a h : ℝ}

theorem ban_iff (hp : 0 < p) (hh : 0 ≤ h) (hw : ∀ i ∈ I, 0 < w i) (hg : ∀ i ∈ I, 0 ≤ g i) (level : ∀ i ∈ I, a ≤ y i) (less : ∀ i ∈ I, a - h ≤ y i - g i) :
    (∀ φ, Chooser φ → ∑ i ∈ I, w i * (φ (y i) - φ (y i - g i)) ≤ p * (φ a - φ (a - h))) ↔ ∑ i ∈ I, w i * g i ≤ p * h := by
  have k := high_payers_iff (I := (univ : Finset Unit)) (w := fun _ => p) (d := fun _ => a - h) (g := fun _ => h) (J := I) (v := w) (y := y) (c := g) (fun _ _ => hp) hw (fun _ _ => hh) hg fun _ _ j hj =>
    ⟨less j hj, by rw [sub_add_cancel]; exact level j hj⟩
  simpa only [Accepted, univ_unique, sum_singleton, sub_add_cancel] using k

theorem take_never (hp : 0 < p) (hh : 0 < h) (level : ∀ i ∈ I, a ≤ y i) (hg : ∀ i ∈ I, 0 ≤ g i) (less : ∀ i ∈ I, a - h < y i - g i) :
    ¬ ∀ φ, Chooser φ → p * (φ a - φ (a - h)) ≤ ∑ i ∈ I, w i * (φ (y i) - φ (y i - g i)) := by
  obtain ⟨k, hk1, hk2, hk3⟩ : ∃ k, a - h < k ∧ k ≤ a ∧ ∀ i ∈ I, k ≤ y i - g i := by
    rcases I.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, by linarith, le_rfl, by simp⟩
    · obtain ⟨m, hm, hmin⟩ := exists_min_image I (fun i => y i - g i) hne
      exact ⟨min a (y m - g m), lt_min (by linarith) (less m hm), min_le_left _ _, fun i hi => (min_le_right _ _).trans (hmin i hi)⟩
  intro H
  have := H _ (chooser_min k)
  rw [sum_eq_zero fun i hi => by rw [min_eq_right (hk3 i hi), min_eq_right ((hk3 i hi).trans (by linarith [hg i hi])), sub_self, mul_zero], min_eq_right hk2, min_eq_left hk1.le] at this
  exact absurd this (not_le.2 (mul_pos hp (sub_pos.2 hk1)))

theorem ban_or_split (hp : 0 < p) (hh : 0 < h) (hw : ∀ i ∈ I, 0 < w i) (hg : ∀ i ∈ I, 0 ≤ g i) (level : ∀ i ∈ I, a ≤ y i) (less : ∀ i ∈ I, a - h < y i - g i) :
    ((¬ ∀ φ, Chooser φ → ∑ i ∈ I, w i * (φ (y i) - φ (y i - g i)) ≤ p * (φ a - φ (a - h))) ∧ ¬ ∀ φ, Chooser φ → p * (φ a - φ (a - h)) ≤ ∑ i ∈ I, w i * (φ (y i) - φ (y i - g i))) ↔ p * h < ∑ i ∈ I, w i * g i := by
  rw [ban_iff hp hh.le hw hg level fun i hi => (less i hi).le, not_le]
  exact and_iff_left (take_never hp hh level hg less)

end Taking

section Generations

variable {a g : ℝ} {L : ℕ → ℝ} {N : ℕ}

theorem bound_iff (hg : 0 ≤ g) (hL : ∀ n, 0 ≤ L n) :
    (∀ φ, Chooser φ → φ (a + g) - φ a ≤ ∑ n ∈ range N, (φ a - φ (a - L n))) ↔ g ≤ ∑ n ∈ range N, L n := by
  have k := high_payers_iff (I := range N) (w := fun _ => 1) (d := fun n => a - L n) (g := L) (J := (univ : Finset Unit)) (v := fun _ => 1) (y := fun _ => a + g) (c := fun _ => g) (fun _ _ => one_pos) (fun _ _ => one_pos)
    (fun n _ => hL n) (fun _ _ => hg) fun n _ _ _ => ⟨by linarith [hL n], by linarith⟩
  simpa only [Accepted, univ_unique, sum_singleton, sub_add_cancel, add_sub_cancel_right, one_mul] using k

theorem dwindling_split (hL : ∀ n, 0 < L n) (hs : Summable L) (less : ∑' n, L n < g) (hN : 0 < N) :
    (¬ ∀ φ, Chooser φ → φ (a + g) - φ a ≤ ∑ n ∈ range N, (φ a - φ (a - L n))) ∧ ¬ ∀ φ, Chooser φ → ∑ n ∈ range N, (φ a - φ (a - L n)) ≤ φ (a + g) - φ a := by
  have h1 : ∑ n ∈ range N, L n < g := (hs.sum_le_tsum _ fun n _ => (hL n).le).trans_lt less
  have hg : 0 < g := (sum_nonneg fun n _ => (hL n).le).trans_lt h1
  refine ⟨fun H => absurd ((bound_iff hg.le fun n => (hL n).le).1 H) (not_le.2 h1), fun H => ?_⟩
  have := H _ (chooser_min a)
  rw [min_eq_right (by linarith : a ≤ a + g), min_self, sub_self, sum_congr rfl fun n _ => by rw [min_eq_left (by linarith [hL n] : a - L n ≤ a), sub_sub_cancel]] at this
  exact absurd this (not_le.2 (sum_pos (fun n _ => hL n) ⟨0, mem_range.2 hN⟩))

end Generations

section Sure

variable {w y : ι → ℝ} {c L t : ℝ}

theorem sure_cost_iff (hw : ∀ s ∈ I, 0 < w s) (hw' : ∀ s ∈ J, 0 < w s) (hc : 0 ≤ c) (hcL : c ≤ L) (bad : ∀ s ∈ I, ∀ r ∈ J, y s ≤ y r) :
    (∀ φ, Chooser φ → ∑ s ∈ I, w s * φ (y s - L) + ∑ s ∈ J, w s * φ (y s) ≤ ∑ s ∈ I, w s * φ (y s - c) + ∑ s ∈ J, w s * φ (y s - c)) ↔ (∑ s ∈ J, w s) * c ≤ (∑ s ∈ I, w s) * (L - c) := by
  have k := high_payers_iff (I := I) (w := w) (d := fun s => y s - L) (g := fun _ => L - c) (J := J) (v := w) (y := y) (c := fun _ => c) hw hw' (fun _ _ => sub_nonneg.2 hcL) (fun _ _ => hc) fun s hs r hr =>
    ⟨by linarith [bad s hs r hr], by linarith [bad s hs r hr]⟩
  rw [sum_mul, sum_mul, ← k]
  refine forall₂_congr fun φ _ => ?_
  have e : ∀ s, y s - L + (L - c) = y s - c := fun s => by ring
  simp only [e, mul_sub, sum_sub_distrib]
  constructor <;> intro H <;> linarith

theorem sure_cost_share (hw : ∀ s ∈ I, 0 < w s) (hw' : ∀ s ∈ J, 0 < w s) (hc : 0 ≤ c) (hcL : c ≤ L) (bad : ∀ s ∈ I, ∀ r ∈ J, y s ≤ y r) (one : ∑ s ∈ I, w s + ∑ s ∈ J, w s = 1) :
    (∀ φ, Chooser φ → ∑ s ∈ I, w s * φ (y s - L) + ∑ s ∈ J, w s * φ (y s) ≤ ∑ s ∈ I, w s * φ (y s - c) + ∑ s ∈ J, w s * φ (y s - c)) ↔ c ≤ (∑ s ∈ I, w s) * L := by
  rw [sure_cost_iff hw hw' hc hcL bad, eq_sub_iff_add_eq'.2 one]
  constructor <;> intro H <;> nlinarith

end Sure

section Example

example : ((¬ ∀ φ, Chooser φ → ∑ _i : Fin 5, (1 : ℝ) * (φ 10 - φ (10 - 3)) ≤ 1 * (φ 10 - φ (10 - 10))) ∧ ¬ ∀ φ, Chooser φ → (1 : ℝ) * (φ 10 - φ (10 - 10)) ≤ ∑ _i : Fin 5, (1 : ℝ) * (φ 10 - φ (10 - 3))) :=
  (ban_or_split (I := (univ : Finset (Fin 5))) (w := fun _ => 1) (y := fun _ => 10) (g := fun _ => 3) one_pos (by norm_num) (fun _ _ => one_pos) (fun _ _ => by norm_num) (fun _ _ => le_rfl) fun _ _ => by norm_num).2 (by norm_num)

example : ∀ φ, Chooser φ → ∑ _i : Fin 3, (1 : ℝ) * (φ 10 - φ (10 - 3)) ≤ 1 * (φ 10 - φ (10 - 10)) :=
  (ban_iff (I := (univ : Finset (Fin 3))) (w := fun _ => 1) (y := fun _ => 10) (g := fun _ => 3) one_pos (by norm_num) (fun _ _ => one_pos) (fun _ _ => by norm_num) (fun _ _ => le_rfl) fun _ _ => by norm_num).2 (by norm_num)

example {N : ℕ} (hN : 0 < N) :
    (¬ ∀ φ, Chooser φ → φ (5 + 5 / 2) - φ 5 ≤ ∑ n ∈ range N, (φ 5 - φ (5 - (1 / 2 : ℝ) ^ n))) ∧ ¬ ∀ φ, Chooser φ → ∑ n ∈ range N, (φ 5 - φ (5 - (1 / 2 : ℝ) ^ n)) ≤ φ (5 + 5 / 2) - φ 5 :=
  dwindling_split (fun n => by positivity) summable_geometric_two (by rw [tsum_geometric_two]; norm_num) hN

example : ∀ φ, Chooser φ → ∑ _s ∈ ({0} : Finset (Fin 2)), (1 / 4 : ℝ) * φ (![6, 9] _s - 5) + ∑ _s ∈ ({1} : Finset (Fin 2)), (3 / 4 : ℝ) * φ (![6, 9] _s) ≤
    ∑ _s ∈ ({0} : Finset (Fin 2)), (1 / 4 : ℝ) * φ (![6, 9] _s - 1) + ∑ _s ∈ ({1} : Finset (Fin 2)), (3 / 4 : ℝ) * φ (![6, 9] _s - 1) := by
  have h := (sure_cost_iff (I := ({0} : Finset (Fin 2))) (J := {1}) (w := ![1 / 4, 3 / 4]) (y := ![6, 9]) (c := 1) (L := 5) (by simp) (by simp) (by norm_num) (by norm_num) (by simp; norm_num)).2 (by simp; norm_num)
  intro φ hφ
  simpa using h φ hφ

end Example

end Lex.OneForMany
