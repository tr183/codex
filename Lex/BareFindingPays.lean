import Lex.BareDoubtRange

namespace Lex.BareFindingPays

open Finset BareDoubtRange

theorem finding_never_pays (n : ℕ) : ¬ ∀ t : ℝ, 1 * (min 3 t - min (3 - 3) t) ≤
    (n : ℝ) * (2 * (min 3 t - min (3 - 3) t) - 2 * (min 1 t - min (1 - 1) t)) := fun h => by
  have := h 1
  norm_num at this

theorem finding_pays_from {ι κ : Type*} {P : Finset ι} {Hd : Finset κ} {v c y : ι → ℝ} {u f x : κ → ℝ} {w z m n : ℝ}
    (hv : ∀ i ∈ P, 0 ≤ v i) (hc : ∀ i ∈ P, 0 ≤ c i) (hu : ∀ k ∈ Hd, 0 ≤ u k) (hf : ∀ k ∈ Hd, 0 ≤ f k) (hm : 0 < m)
    (hn : 0 ≤ n) (hstart : ∀ i ∈ P, z ≤ y i) (hend : ∀ i ∈ P, z - m ≤ y i - c i) (hstart' : ∀ k ∈ Hd, z ≤ x k)
    (hend' : ∀ k ∈ Hd, z - m ≤ x k - f k) (hsum : ∑ i ∈ P, v i * c i ≤ n * (w * m - ∑ k ∈ Hd, u k * f k)) (t : ℝ) :
    ∑ i ∈ P, v i * (min (y i) t - min (y i - c i) t) ≤
      n * (w * (min z t - min (z - m) t) - ∑ k ∈ Hd, u k * (min (x k) t - min (x k - f k) t)) := by
  have g0 : 0 ≤ min z t - min (z - m) t := sub_nonneg.2 (min_le_min_right t (by linarith))
  have h1 := start_high_enough (w := (∑ i ∈ P, v i * c i) / m) hv hc hm hstart hend
    (le_of_eq (div_mul_cancel₀ _ hm.ne').symm) t
  have h2 := start_high_enough (w := (∑ k ∈ Hd, u k * f k) / m) hu hf hm hstart' hend'
    (le_of_eq (div_mul_cancel₀ _ hm.ne').symm) t
  have h3 : (∑ i ∈ P, v i * c i) / m ≤ n * (w - (∑ k ∈ Hd, u k * f k) / m) := by
    rw [div_le_iff₀ hm, mul_assoc, sub_mul, div_mul_cancel₀ _ hm.ne']
    exact hsum
  calc ∑ i ∈ P, v i * (min (y i) t - min (y i - c i) t)
      ≤ (∑ i ∈ P, v i * c i) / m * (min z t - min (z - m) t) := h1
    _ ≤ n * (w - (∑ k ∈ Hd, u k * f k) / m) * (min z t - min (z - m) t) := mul_le_mul_of_nonneg_right h3 g0
    _ = n * (w * (min z t - min (z - m) t) - (∑ k ∈ Hd, u k * f k) / m * (min z t - min (z - m) t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hn

example (t : ℝ) : ∑ _i : Fin 1, (1 : ℝ) * (min 3 t - min (3 - 3) t) ≤
    1 * (2 * (min 3 t - min (3 - 3) t) - ∑ _k : Fin 1, (2 : ℝ) * (min 3 t - min (3 - 1) t)) :=
  finding_pays_from (P := univ) (Hd := univ) (v := fun _ => 1) (c := fun _ => 3) (y := fun _ => 3) (u := fun _ => 2)
    (f := fun _ => 1) (x := fun _ => 3) (w := 2) (z := 3) (m := 3) (n := 1) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (by norm_num) (by norm_num) (fun _ _ => le_rfl) (fun _ _ => by norm_num)
    (fun _ _ => le_rfl) (fun _ _ => by norm_num) (by simp; norm_num) t

end Lex.BareFindingPays
