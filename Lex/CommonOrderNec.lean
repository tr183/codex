import Lex.CommonOrder

open Finset

namespace Lex
namespace CommonOrder

variable {σ ι : Type*} [DecidableEq σ] [DecidableEq ι]

def swapAt (d : σ → ι → ℝ) (u : σ) (i j : ι) : σ → ι → ℝ :=
  fun t k => if t = u then d t (Equiv.swap i j k) else d t k

theorem avg_swapAt {S : Finset σ} (p : σ → ℝ) (d : σ → ι → ℝ) {u : σ} (hu : u ∈ S) (i j k : ι) :
    avg S p (swapAt d u i j) k = avg S p d k + p u * (d u (Equiv.swap i j k) - d u k) := by
  unfold avg swapAt
  have : ∀ t ∈ S, p t * (if t = u then d t (Equiv.swap i j k) else d t k) =
      p t * d t k + (if u = t then p t * (d u (Equiv.swap i j k) - d u k) else 0) := by
    intro t _
    by_cases h : t = u
    · subst h; simp; ring
    · simp [h, Ne.symm h]
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq S u, if_pos hu]

theorem stateValue_swapAt {I : Finset ι} (c : ℝ) (φ : ℝ → ℝ) (d : σ → ι → ℝ) (u t : σ) {i j : ι} (hi : i ∈ I)
    (hj : j ∈ I) : ∑ k ∈ I, c * φ (swapAt d u i j t k) = ∑ k ∈ I, c * φ (d t k) := by
  unfold swapAt
  by_cases ht : t = u
  · simp only [ht, ite_true]
    refine Equiv.Perm.sum_comp (Equiv.swap i j) I (fun k => c * φ (d u k)) ?_
    intro a ha
    by_contra hn
    have hai : a ≠ i := fun h => hn (h ▸ hi)
    have haj : a ≠ j := fun h => hn (h ▸ hj)
    exact ha (Equiv.swap_apply_of_ne_of_ne hai haj)
  · simp [ht]

theorem swap_reverses {S : Finset σ} {p : σ → ℝ} {I : Finset ι} (hp : ∀ s ∈ S, 0 < p s) {c : ℝ} (hc : 0 < c)
    {d : σ → ι → ℝ} {u : σ} (hu : u ∈ S) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hu' : d u j < d u i)
    (havg : avg S p d i ≤ avg S p d j) :
    ∑ k ∈ I, c * min (avg S p (swapAt d u i j) k) (avg S p d i) <
      ∑ k ∈ I, c * min (avg S p d k) (avg S p d i) := by
  have hij : i ≠ j := fun h => by rw [h] at hu'; exact lt_irrefl _ hu'
  set e := p u * (d u i - d u j) with he
  have hepos : 0 < e := mul_pos (hp u hu) (by linarith)
  have hk : ∀ k ∈ I, c * min (avg S p (swapAt d u i j) k) (avg S p d i) =
      c * min (avg S p d k) (avg S p d i) - (if i = k then c * e else 0) := by
    intro k _
    rw [avg_swapAt p d hu]
    by_cases hki : k = i
    · subst hki
      rw [Equiv.swap_apply_left, if_pos rfl, min_eq_left (by linarith), min_self]
      rw [he]; ring
    by_cases hkj : k = j
    · subst hkj
      rw [Equiv.swap_apply_right, if_neg hij, min_eq_right (by nlinarith [hp u hu]), min_eq_right havg]
      ring
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, if_neg (Ne.symm hki)]
      ring_nf
  rw [sum_congr rfl hk, sum_sub_distrib, sum_ite_eq I i, if_pos hi]
  nlinarith

theorem reverses_of_not_common {S : Finset σ} {p : σ → ℝ} {I : Finset ι} (hp : ∀ s ∈ S, 0 < p s) {c : ℝ}
    (hc : 0 < c) {d : σ → ι → ℝ} (hd : ¬ Common S I d) :
    ∃ f : σ → ι → ℝ, (∀ s ∈ S, ∀ φ, Chooser φ → ∑ k ∈ I, c * φ (d s k) ≤ ∑ k ∈ I, c * φ (f s k)) ∧
      ∃ τ, ∑ k ∈ I, c * min (avg S p f k) τ < ∑ k ∈ I, c * min (avg S p d k) τ := by
  unfold Common at hd
  push_neg at hd
  obtain ⟨s, hs, s', hs', i, hi, j, hj, hlt, hgt⟩ := hd
  rcases le_or_gt (avg S p d i) (avg S p d j) with h | h
  · refine ⟨swapAt d s' i j, fun t _ φ _ => (stateValue_swapAt c φ d s' t hi hj).ge, avg S p d i, ?_⟩
    exact swap_reverses hp hc hs' hi hj hgt h
  · refine ⟨swapAt d s j i, fun t _ φ _ => (stateValue_swapAt c φ d s t hj hi).ge, avg S p d j, ?_⟩
    exact swap_reverses hp hc hs hj hi hlt h.le

theorem common_iff {S : Finset σ} {p : σ → ℝ} {I : Finset ι} (hp : ∀ s ∈ S, 0 < p s) (hp1 : ∑ s ∈ S, p s = 1)
    {c : ℝ} (hc : 0 < c) (d : σ → ι → ℝ) :
    Common S I d ↔ ∀ f : σ → ι → ℝ,
      (∀ s ∈ S, ∀ φ, Chooser φ → ∑ k ∈ I, c * φ (d s k) ≤ ∑ k ∈ I, c * φ (f s k)) →
        ∀ φ, Chooser φ → ∑ k ∈ I, c * φ (avg S p d k) ≤ ∑ k ∈ I, c * φ (avg S p f k) := by
  constructor
  · intro hd f hst
    exact prefers_avg_of_common hp hp1 (fun _ => c) (fun _ _ => hc.le) hd hst
  · intro h
    by_contra hd
    obtain ⟨f, hst, τ, hτ⟩ := reverses_of_not_common hp hc hd
    have := h f hst (fun x => min x τ) (chooser_min τ)
    linarith

end CommonOrder
end Lex
