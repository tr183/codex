import Lex.ChooserFacts

namespace Lex
namespace CoverageVertex

open Finset

theorem cover_of_vertices {E ι κ : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} (hK : Convex ℝ K)
    (g : κ → E → ℝ) (hg : ∀ j, ConcaveOn ℝ K (g j)) (h : E → ℝ) (hh : ConcaveOn ℝ K h)
    (V : Finset ι) (w : ι → ℝ) (p : ι → E) (hw0 : ∀ i ∈ V, 0 ≤ w i) (hw1 : ∑ i ∈ V, w i = 1)
    (hp : ∀ i ∈ V, p i ∈ K) (hweak : ∀ i ∈ V, ∀ j, 0 ≤ g j (p i)) (hstrict : ∀ i ∈ V, 0 < h (p i)) :
    V.centerMass w p ∈ K ∧ (∀ j, 0 ≤ g j (V.centerMass w p)) ∧ 0 < h (V.centerMass w p) := by
  have h1 : (0 : ℝ) < ∑ i ∈ V, w i := by rw [hw1]; exact one_pos
  have cm : ∀ f : E → ℝ, V.centerMass w (f ∘ p) = ∑ i ∈ V, w i * f (p i) := by
    intro f
    simp [centerMass, hw1, smul_eq_mul]
  refine ⟨hK.centerMass_mem hw0 h1 hp, fun j => ?_, ?_⟩
  · have := (hg j).le_map_centerMass hw0 h1 hp
    rw [cm] at this
    exact le_trans (sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (hweak i hi j)) this
  · have := hh.le_map_centerMass hw0 h1 hp
    rw [cm] at this
    refine lt_of_lt_of_le ?_ this
    obtain ⟨i, hi, hwi⟩ : ∃ i ∈ V, 0 < w i := by
      by_contra hne
      have : ∑ i ∈ V, w i ≤ 0 := sum_nonpos fun i hi => not_lt.1 fun hw => hne ⟨i, hi, hw⟩
      linarith
    exact sum_pos' (fun k hk => mul_nonneg (hw0 k hk) (hstrict k hk).le) ⟨i, hi, mul_pos hwi (hstrict i hi)⟩

theorem diag_pos_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    0 < ∑ i ∈ s, f i ↔ ∃ i ∈ s, 0 < f i :=
  sum_pos_iff_of_nonneg hf

def val3 (φ : ℝ → ℝ) (x y z : ℝ) : ℝ := φ x + φ y + φ z

theorem hearing_weak {φ : ℝ → ℝ} (hφ : Chooser φ) {t : ℝ} (h4 : t ≤ 4) :
    val3 φ (10 + t) 1 (20 - t) ≤ val3 φ 14 1 16 := by
  unfold val3
  have := Chooser.two_point_spread hφ (a := 10 + t) (b := 14) (c := 16) (d := 20 - t) (by linarith) (by linarith)
    (by linarith)
  linarith

theorem hearing_strict {t : ℝ} (h4 : t < 4) :
    val3 (fun x => min x 14) (10 + t) 1 (20 - t) < val3 (fun x => min x 14) 14 1 16 := by
  unfold val3
  beta_reduce
  rw [min_eq_left (by linarith : 10 + t ≤ 14), min_eq_right (by linarith : (14 : ℝ) ≤ 20 - t)]
  norm_num
  linarith

theorem hearing_twin (φ : ℝ → ℝ) : val3 φ (10 + 4) 1 (20 - 4) = val3 φ 14 1 16 := by
  norm_num [val3]

theorem named_payer_needs {lam b₁ b₂ : ℝ} (hl : 1 ≤ lam)
    (hu : val3 id 2 6 20 ≤ val3 id b₁ (5 + b₂) (25 - lam * (b₁ + b₂)))
    (hc : val3 (fun x => min x 6) 2 6 20 ≤ val3 (fun x => min x 6) b₁ (5 + b₂) (25 - lam * (b₁ + b₂))) :
    lam ≤ 5 / 3 := by
  simp only [val3, id] at hu hc
  norm_num at hc
  have m1 : min b₁ 6 ≤ b₁ := min_le_left _ _
  have m2 : min (5 + b₂) 6 ≤ 5 + b₂ := min_le_left _ _
  have m2' : min (5 + b₂) 6 ≤ 6 := min_le_right _ _
  have m3 : min (25 - lam * (b₁ + b₂)) 6 ≤ 6 := min_le_right _ _
  have hb1 : 2 ≤ b₁ := by linarith
  have hb : 3 ≤ b₁ + b₂ := by linarith
  have ht : (lam - 1) * (b₁ + b₂) ≤ 2 := by nlinarith
  nlinarith

theorem named_payer_weak {φ : ℝ → ℝ} (hφ : Chooser φ) {lam : ℝ} (hl : lam ≤ 5 / 3) :
    val3 φ 2 6 20 ≤ val3 φ 3 5 (25 - lam * 3) := by
  unfold val3
  have hs := Chooser.two_point_spread hφ (a := 2) (b := 3) (c := 5) (d := 6) (by norm_num) (by norm_num) (by norm_num)
  have hm : φ 20 ≤ φ (25 - lam * 3) := hφ.1 (by linarith)
  linarith

theorem named_payer_strict {lam : ℝ} (hl : lam ≤ 5 / 3) :
    val3 (fun x => min x 3) 2 6 20 < val3 (fun x => min x 3) 3 5 (25 - lam * 3) := by
  unfold val3
  beta_reduce
  rw [min_eq_right (by linarith : (3 : ℝ) ≤ 25 - lam * 3)]
  norm_num

theorem not_beaten_by_draw_of_weights {ι M : Type*} [Fintype M] (s : Finset ι) (v : ι → M → ℝ) (i : ι)
    (y : M → ℝ) (hy : ∀ m, 0 < y m) (hbest : ∀ j ∈ s, ∑ m, y m * v j m ≤ ∑ m, y m * v i m)
    (l : ι → ℝ) (hl0 : ∀ j ∈ s, 0 ≤ l j) (hl1 : ∑ j ∈ s, l j = 1) :
    ¬ ((∀ m, v i m ≤ ∑ j ∈ s, l j * v j m) ∧ ∃ m, v i m < ∑ j ∈ s, l j * v j m) := by
  rintro ⟨hge, m₀, hlt⟩
  have hmix : ∑ m, y m * (∑ j ∈ s, l j * v j m) ≤ ∑ m, y m * v i m := by
    calc ∑ m, y m * (∑ j ∈ s, l j * v j m) = ∑ j ∈ s, l j * ∑ m, y m * v j m := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
      _ ≤ ∑ j ∈ s, l j * ∑ m, y m * v i m :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hbest j hj) (hl0 j hj)
      _ = ∑ m, y m * v i m := by rw [← Finset.sum_mul, hl1, one_mul]
  have hstrict : ∑ m, y m * v i m < ∑ m, y m * (∑ j ∈ s, l j * v j m) :=
    Finset.sum_lt_sum (fun m _ => mul_le_mul_of_nonneg_left (hge m) (hy m).le)
      ⟨m₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt (hy m₀)⟩
  linarith

end CoverageVertex
end Lex
