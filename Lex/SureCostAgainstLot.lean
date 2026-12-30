import Lex.CheckFundingAPG
import Lex.FiniteLots

namespace Lex.SureCostAgainstLot

open Finset FiniteLots Contract

section Draft

variable {ι δ : Type*} [Fintype δ] {I : Finset ι} {α w' : ι → ℝ} {π : δ → ℝ} {x : δ → ι → ℝ} {φ : ℝ → ℝ}

def mean (π : δ → ℝ) (x : δ → ι → ℝ) (i : ι) : ℝ := ∑ d, π d * x d i

theorem draws_le_mean (hφ : Chooser φ) (hπ : ∀ d, 0 ≤ π d) (one : ∑ d, π d = 1) (i : ι) : ∑ d, π d * φ (x d i) ≤ φ (mean π x i) := by
  have := hφ.2.le_map_sum (t := univ) (w := π) (p := fun d => x d i) (fun d _ => hπ d) one fun d _ => Set.mem_univ _
  simpa only [smul_eq_mul, mean] using this

theorem draft_rejected (hφ : Chooser φ) (hα : ∀ i ∈ I, 0 ≤ α i) (hπ : ∀ d, 0 ≤ π d) (one : ∑ d, π d = 1)
    (total : ∑ i ∈ I, α i * mean π x i ≤ ∑ i ∈ I, α i * w' i)
    (above : ∀ i ∈ I, ∀ j ∈ I, mean π x i < w' i → w' j < mean π x j → w' i ≤ w' j) :
    ∑ i ∈ I, α i * φ (mean π x i) ≤ ∑ i ∈ I, α i * φ (w' i) ∧ ∑ i ∈ I, α i * ∑ d, π d * φ (x d i) ≤ ∑ i ∈ I, α i * φ (w' i) := by
  have h := CheckFundingAPG.sum_le_of_pairs_w I hφ α (mean π x) w' hα total fun i hi j hj h1 h2 =>
    ⟨h1.le.trans (above i hi j hj h1 h2), (above i hi j hj h1 h2).trans h2.le⟩
  exact ⟨h, (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (draws_le_mean hφ hπ one i) (hα i hi)).trans h⟩

end Draft

variable {a k q L t n : ℝ}

theorem sure_cost_iff (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (∀ φ, Chooser φ → (1 - q) * φ a + q * φ (a - L) ≤ φ (a - k)) ↔ k ≤ q * L := by
  constructor
  · intro h
    have := h id chooser_id
    simp only [id] at this; linarith
  · intro h φ hφ
    have h2 := hφ.2.2 (Set.mem_univ a) (Set.mem_univ (a - L)) (sub_nonneg.2 h1) h0 (by ring)
    simp only [smul_eq_mul] at h2
    refine h2.trans (hφ.1 ?_)
    linarith

theorem sure_cost_averaged_iff : (∀ φ, Chooser φ → φ (a - q * L) ≤ φ (a - k)) ↔ k ≤ q * L :=
  ⟨fun h => by have := h id chooser_id; simp only [id] at this; linarith, fun h φ hφ => hφ.1 (by linarith)⟩

theorem others_split (hn : 0 < n) (hk : 0 < k) (hL : 0 ≤ L) (below : t - k < a - L) (total : n * k < q * L) :
    (∃ φ, Chooser φ ∧ φ a + n * φ (t - k) < (1 - q) * φ a + q * φ (a - L) + n * φ t) ∧
      ∃ φ, Chooser φ ∧ (1 - q) * φ a + q * φ (a - L) + n * φ t < φ a + n * φ (t - k) := by
  refine ⟨⟨(min · (min t (a - L))), chooser_min _, ?_⟩, id, chooser_id, ?_⟩
  · have h1 := min_le_left t (a - L)
    have h2 := min_le_right t (a - L)
    show min a (min t (a - L)) + n * min (t - k) (min t (a - L)) < (1 - q) * min a (min t (a - L)) + q * min (a - L) (min t (a - L)) + n * min t (min t (a - L))
    rw [min_eq_right (show min t (a - L) ≤ a by linarith), min_eq_right h2, min_eq_right h1, min_eq_left (show t - k ≤ min t (a - L) from le_min (by linarith) below.le)]
    have h3 : t - k < min t (a - L) := lt_min (by linarith) below
    nlinarith
  · simp only [id]; linarith

example : (∃ φ, Chooser φ ∧ φ 10 + 1 * φ (5 - 2) < (1 - 1 / 2) * φ 10 + 1 / 2 * φ (10 - 6) + 1 * φ 5) ∧
    ∃ φ, Chooser φ ∧ (1 - 1 / 2) * φ 10 + 1 / 2 * φ (10 - 6) + 1 * φ 5 < φ 10 + 1 * φ (5 - 2) :=
  others_split one_pos two_pos (by norm_num) (by norm_num) (by norm_num)

theorem less_apart {x y x' y' : ℝ} (sum : x + y = x' + y') (hx : min x' y' ≤ x) (hy : min x' y' ≤ y) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    φ x' + φ y' ≤ φ x + φ y := by
  have h := (show Weak univ (fun _ : Fin 2 => (1 : ℝ)) ![x, y] ![x', y'] from weak_iff_caps.2 fun c => by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rcases min_le_iff.1 (le_refl (min x' y')) with h1 | h1 <;>
      rcases le_total x' c with h2 | h2 <;> rcases le_total y' c with h3 | h3 <;> rcases le_total x c with h4 | h4 <;> rcases le_total y c with h5 | h5 <;>
        simp only [min_eq_left, min_eq_right, h2, h3, h4, h5] <;> linarith) φ hφ
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] using h

theorem nearer_better {a b c p p' : ℝ} (near : |(a - p * c) - (b - (1 - p) * c)| ≤ |(a - p' * c) - (b - (1 - p') * c)|) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    φ (a - p' * c) + φ (b - (1 - p') * c) ≤ φ (a - p * c) + φ (b - (1 - p) * c) := by
  refine less_apart (by ring) ?_ ?_ hφ <;> rcases abs_cases ((a - p * c) - (b - (1 - p) * c)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases abs_cases ((a - p' * c) - (b - (1 - p') * c)) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3] at near <;> rw [min_le_iff]
  all_goals first | exact Or.inl (by linarith) | exact Or.inr (by linarith)

example (p : ℝ) {φ : ℝ → ℝ} (hφ : Chooser φ) : φ (10 - p * 4) + φ (12 - (1 - p) * 4) ≤ φ 9 + φ 9 := by
  have h := nearer_better (a := 10) (b := 12) (c := 4) (p := 1 / 4) (p' := p) (by norm_num) hφ
  norm_num at h
  exact h

end Lex.SureCostAgainstLot
