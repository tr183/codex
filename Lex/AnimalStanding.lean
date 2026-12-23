import Lex.EqualRights

open Finset Filter

namespace Lex.AnimalStanding

open Contract EqualRights

variable {W : World}

theorem credence_le_one (C : Contract W) {a h : W.Being} {p : ℝ} (ha : W.kind a = .animal) (hh : W.kind h = .human)
    (hs : W.Single h) (hp : C.chance a = p * C.chance h) : p ≤ 1 := by
  have h1 := chance_animal_le (C := C) ha hh hs
  have h2 := C.chance_pos h
  rw [hp] at h1
  exact le_of_mul_le_mul_right (by rwa [one_mul]) h2

theorem credence_compare (C : Contract W) (p c n : W.Being → ℝ) (hc : ∀ b, C.chance b = p b * c b) (T : ℕ)
    (φ : ℝ → ℝ) (w w' : C.State → W.Being → ℝ) :
    valueP C T φ w' ≤ valueP C T φ w ↔
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * c b * (p b * φ (w' s b) + (1 - p b) * φ (n b)) ≤
        ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * c b * (p b * φ (w s b) + (1 - p b) * φ (n b)) := by
  have key : ∀ v : C.State → W.Being → ℝ,
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * c b * (p b * φ (v s b) + (1 - p b) * φ (n b)) =
        valueP C T φ v + ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * c b * ((1 - p b) * φ (n b)) := by
    intro v
    unfold valueP
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hc b]
    ring
  rw [key w, key w', add_le_add_iff_right]

def val (a : ℝ) (φ : ℝ → ℝ) (x : ℝ × ℝ) : ℝ := φ x.1 + a * φ x.2

theorem equal_at_one :
    (∀ φ, Chooser φ → val 1 φ (2, 0) ≤ val 1 φ (1, 1)) ∧ ∃ φ, Chooser φ ∧ val 1 φ (2, 0) < val 1 φ (1, 1) := by
  constructor
  · intro φ hφ
    have h := hφ.2.2 (Set.mem_univ (2 : ℝ)) (Set.mem_univ (0 : ℝ)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    norm_num at h
    unfold val
    linarith
  · exact ⟨_, chooser_min 1, by norm_num [val]⟩

theorem split_below_one {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    val a id (1, 1) < val a id (2, 0) ∧ val a (fun x => min x 1) (2, 0) < val a (fun x => min x 1) (1, 1) := by
  constructor
  · simp only [val, id]; linarith
  · norm_num [val]; exact h0

end Lex.AnimalStanding
