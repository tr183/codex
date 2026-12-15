import Mathlib

namespace Lex.BranchCopies

open Finset

variable {σ : Type*} [Fintype σ]

theorem branch_weights_derived {k : σ → ℕ} (hk : ∀ s, 0 < k s) (p : σ → ℝ) (w : (s : σ) → Fin (k s) → ℝ)
    (heq : ∀ s i j, w s i = w s j) (hsum : ∀ s, ∑ i, w s i = p s) (s : σ) (i : Fin (k s)) :
    w s i = p s / k s := by
  have hk' : (0 : ℝ) < k s := by exact_mod_cast hk s
  have : ∑ j : Fin (k s), w s j = (k s : ℝ) * w s i := by
    rw [Finset.sum_congr rfl (fun j _ => heq s j i)]
    simp
  rw [eq_div_iff hk'.ne', mul_comm, ← this, hsum s]

noncomputable def branchVal (k : σ → ℕ) (p : σ → ℝ) (φ : ℝ → ℝ) (x : σ → ℝ) : ℝ :=
  ∑ s, ∑ _i : Fin (k s), p s / k s * φ (x s)

theorem branch_invariant {k : σ → ℕ} (hk : ∀ s, 0 < k s) (p : σ → ℝ) (φ : ℝ → ℝ) (x : σ → ℝ) :
    branchVal k p φ x = ∑ s, p s * φ (x s) := by
  unfold branchVal
  refine Finset.sum_congr rfl fun s _ => ?_
  have hk' : (k s : ℝ) ≠ 0 := by exact_mod_cast (hk s).ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

noncomputable def terminalVal (k : σ → ℕ) (φ : ℝ → ℝ) (x : σ → ℝ) : ℝ :=
  (∑ s, ∑ _i : Fin (k s), φ (x s)) / ∑ s, (k s : ℝ)

theorem terminal_example :
    terminalVal (fun b : Bool => if b then 2 else 1) id (fun b => if b then 2 else 0) = 4 / 3 ∧
      branchVal (fun b : Bool => if b then 2 else 1) (fun _ => 1 / 2) id (fun b => if b then 2 else 0) = 1 ∧
      ∑ b : Bool, (1 / 2 : ℝ) * id (if b then (2 : ℝ) else 0) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [terminalVal] <;> norm_num
  · simp [branchVal] <;> norm_num
  · simp [Fintype.sum_bool]

theorem terminal_mean_many (m : ℕ) :
    terminalVal (fun b : Bool => if b then m else 1) id (fun b => if b then 2 else 0) = 2 * m / (m + 1) := by
  simp [terminalVal, Fintype.sum_bool] <;> ring

theorem vote_weight_iff {k e : ℕ} (hk : 0 < k) {standing : ℝ} (hs : 0 < standing) :
    (e : ℝ) * (standing / k) = standing ↔ e = k := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  constructor
  · intro h
    rw [mul_div_assoc', div_eq_iff hk'] at h
    have h2 : ((e : ℝ) - k) * standing = 0 := by linarith
    have h3 : (e : ℝ) - k = 0 := by
      rcases mul_eq_zero.mp h2 with h4 | h4
      · exact h4
      · exact absurd h4 hs.ne'
    exact_mod_cast sub_eq_zero.mp h3
  · rintro rfl
    field_simp

end Lex.BranchCopies
