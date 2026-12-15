import Lex.Basic

namespace Lex
namespace ConstLeave

open Finset

theorem chord {φ : ℝ → ℝ} (hφ : Chooser φ) {w X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) (hY : 0 < Y) :
    φ w - φ (w - X) ≤ X / Y * (φ w - φ (w - Y)) := by
  have hl0 : 0 ≤ X / Y := div_nonneg hX hY.le
  have hl1 : X / Y ≤ 1 := (div_le_one hY).2 hXY
  have hc := hφ.2.2 (Set.mem_univ w) (Set.mem_univ (w - Y)) (by linarith : 0 ≤ 1 - X / Y) hl0 (by ring)
  simp only [smul_eq_mul] at hc
  have he : (1 - X / Y) * w + X / Y * (w - Y) = w - X := by
    field_simp
    ring
  rw [he] at hc
  linarith

theorem grant_prefers {φ : ℝ → ℝ} (hφ : Chooser φ) {w q H c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hH : 0 < H)
    (hc : 0 ≤ c) (hthr : c ≤ q * H) : q * φ (w - H) + (1 - q) * φ w ≤ φ (w - c) := by
  have hcH : c ≤ H := hthr.trans (by nlinarith)
  have h1 := chord hφ (w := w) hc hcH hH
  have hD : 0 ≤ φ w - φ (w - H) := sub_nonneg.2 (hφ.1 (by linarith))
  have h2 : c / H ≤ q := by rw [div_le_iff₀ hH]; linarith
  have h3 : c / H * (φ w - φ (w - H)) ≤ q * (φ w - φ (w - H)) := mul_le_mul_of_nonneg_right h2 hD
  linarith

structure Cases (ι : Type*) where
  I : Finset ι
  pr : ι → ℝ
  q : ι → ℝ
  H : ι → ℝ
  c : ι → ℝ
  pr_nonneg : ∀ i, 0 ≤ pr i
  q_nonneg : ∀ i, 0 ≤ q i
  q_le : ∀ i, q i ≤ 1
  H_pos : ∀ i, 0 < H i
  c_nonneg : ∀ i, 0 ≤ c i

namespace Cases

variable {ι : Type*} (K : Cases ι)

def thr (i : ι) : Prop := K.c i ≤ K.q i * K.H i

noncomputable def caseV (φ : ℝ → ℝ) (w : ℝ) (i : ι) (g : Prop) [Decidable g] : ℝ :=
  if g then φ (w - K.c i) else K.q i * φ (w - K.H i) + (1 - K.q i) * φ w

open Classical in

noncomputable def V (φ : ℝ → ℝ) (w : ℝ) (G : ι → Prop) : ℝ := ∑ i ∈ K.I, K.pr i * K.caseV φ w i (G i)

def thrRule : ι → Prop := K.thr

def restricted (J : Set ι) : ι → Prop := fun i => i ∈ J ∧ K.thr i

open Classical in

theorem restricted_leave_dominated {φ : ℝ → ℝ} (hφ : Chooser φ) (w : ℝ) (J : Set ι) :
    K.V φ w (K.restricted J) ≤ K.V φ w K.thrRule := by
  unfold V
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (K.pr_nonneg i)
  unfold caseV restricted thrRule
  by_cases ht : K.thr i
  · by_cases hj : i ∈ J
    · simp [ht, hj]
    · simp only [ht, hj, false_and, if_false, if_true]
      exact grant_prefers hφ (K.q_nonneg i) (K.q_le i) (K.H_pos i) (K.c_nonneg i) ht
  · simp [ht]

open Classical in

theorem restricted_strict (w : ℝ) (J : Set ι) {i₀ : ι} (hi₀ : i₀ ∈ K.I) (hJ : i₀ ∉ J) (hp : 0 < K.pr i₀)
    (hlt : K.c i₀ < K.q i₀ * K.H i₀) : K.V id w (K.restricted J) < K.V id w K.thrRule := by
  unfold V
  refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (K.pr_nonneg i)) ⟨i₀, hi₀, ?_⟩
  · unfold caseV restricted thrRule
    by_cases ht : K.thr i
    · by_cases hj : i ∈ J
      · simp [ht, hj]
      · simp only [ht, hj, false_and, if_false, if_true]
        exact grant_prefers chooser_id (K.q_nonneg i) (K.q_le i) (K.H_pos i) (K.c_nonneg i) ht
    · simp [ht]
  · refine mul_lt_mul_of_pos_left ?_ hp
    have ht : K.thr i₀ := hlt.le
    unfold caseV restricted thrRule
    simp only [ht, hJ, false_and, if_false, if_true, id]
    nlinarith

open Classical in

theorem closed_dominated {φ : ℝ → ℝ} (hφ : Chooser φ) (w : ℝ) :
    K.V φ w (fun _ => False) ≤ K.V φ w K.thrRule := by
  have h := K.restricted_leave_dominated hφ w ∅
  have e : K.restricted ∅ = fun _ => False := by funext i; simp [restricted]
  rwa [e] at h

def FilterWorth (a : ℝ) : Prop := 0 ≤ ∑ i ∈ K.I, K.pr i * (max (K.q i * K.H i - K.c i) 0 - a)

open Classical in

theorem open_minus_closed (w a : ℝ) :
    (K.V id w K.thrRule - ∑ i ∈ K.I, K.pr i * a) - K.V id w (fun _ => False) =
      ∑ i ∈ K.I, K.pr i * (max (K.q i * K.H i - K.c i) 0 - a) := by
  unfold V
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold caseV thrRule thr
  by_cases ht : K.c i ≤ K.q i * K.H i
  · rw [max_eq_left (by linarith)]
    simp only [ht, if_true, if_false, id]
    ring
  · rw [max_eq_right (by linarith)]
    simp only [ht, if_false, id]
    ring

open Classical in

theorem open_ge_closed_iff (w a : ℝ) :
    K.V id w (fun _ => False) ≤ K.V id w K.thrRule - ∑ i ∈ K.I, K.pr i * a ↔ K.FilterWorth a := by
  unfold FilterWorth
  rw [← K.open_minus_closed w a]
  constructor <;> intro h <;> linarith

end Cases

end ConstLeave
end Lex
