import Lex.Axioms

open Finset

namespace Lex.General.Shared

theorem le_zero_of_forall_pos {D S : ℝ} (h : ∀ ε : ℝ, 0 < ε → D ≤ ε * S) : D ≤ 0 := by
  by_contra hD
  push Not at hD
  rcases le_or_gt S 0 with hS | hS
  · have := h 1 one_pos
    linarith
  · have := h (D / (2 * S)) (by positivity)
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hS.ne'] at this
    linarith

theorem pos_sub_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

theorem sum_fst {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] (f : J × X → ℝ) (j : J) :
    ∑ s ∈ Finset.univ.filter (fun s : J × X => s.1 = j), f s = ∑ x, f (j, x) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [hj']
  · simp

theorem controller_insured_iff {X : Type*} {u : ℝ → ℝ} {c π : X → ℝ} {h : ℝ} {s : ℝ} {x : X} :
    (∀ s', 0 ≤ s' → ∀ x', u s' - s' * c x' - s' * (π x' * h) ≤ u s - s * c x - s * (π x * h)) ↔
      ∀ s', 0 ≤ s' → ∀ x', u s' - s' * (c x' + π x' * h) ≤ u s - s * (c x + π x * h) :=
  forall₂_congr fun s' _ => forall_congr' fun x' => ⟨fun H => by linarith, fun H => by linarith⟩

theorem sure_ge_lottery {ι : Type*} {t : Finset ι} {w x : ι → ℝ} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1) {c : ℝ} (hc : ∑ i ∈ t, w i * x i ≤ c) :
    ∑ i ∈ t, w i * φ (x i) ≤ φ c := by
  have hj := hφ.2.le_map_sum hw h1 (fun i _ => Set.mem_univ (x i))
  simp only [smul_eq_mul] at hj
  exact hj.trans (hφ.1 hc)

section Contracts

variable {W : World} {C : Contract W}

theorem eventually_subset_upto (A : Finset W.Being) : ∀ᶠ T in Filter.atTop, A ⊆ W.upto T :=
  Filter.eventually_atTop.2 ⟨A.sup W.gen, fun _ hT _ hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)⟩

theorem welfare_eq_of_not_mem_pair [DecidableEq W.Being] {l l' : C.Law} {a d : W.Being}
    (h : ∀ s b, b ≠ a → b ≠ d → C.welfare l s b = C.welfare l' s b) {s : C.State} {b : W.Being}
    (hb : b ∉ ({a, d} : Finset W.Being)) : C.welfare l s b = C.welfare l' s b := by
  simp only [mem_insert, mem_singleton, not_or] at hb
  exact h s b hb.1 hb.2

open Classical in

theorem expect_ite_phi {l : C.Law} {b : W.Being} {w L : ℝ} {E : C.State → W.Being → Prop} (φ : ℝ → ℝ)
    (h : ∀ s, C.welfare l s b = w - if E s b then L else 0) :
    C.expect φ l b = (∑ s ∈ C.states, C.prob s) * φ w -
      (φ w - φ (w - L)) * ∑ s ∈ C.states, if E s b then C.prob s else 0 := by
  unfold Contract.expect
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h s]
  split_ifs
  · ring
  · rw [sub_zero]; ring

end Contracts

end Lex.General.Shared
