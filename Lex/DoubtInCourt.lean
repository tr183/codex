import Lex.FiniteLots
import Lex.NYDLimitsBurden

namespace Lex.DoubtInCourt

open Finset FiniteLots NYDLimitsBurden

section OneFact

variable {σ : Type*} {S : Finset σ} {p n ρ a : σ → ℝ} {w D K N v : ℝ}

theorem mean (h1 : ∑ s ∈ S, p s = 1) (b c : ℝ) (f : σ → ℝ) : ∑ s ∈ S, p s * (b + f s * c) = b + (∑ s ∈ S, p s * f s) * c := by
  rw [sum_mul]
  calc ∑ s ∈ S, p s * (b + f s * c) = ∑ s ∈ S, (p s * b + p s * f s * c) := sum_congr rfl fun s _ => by ring
    _ = _ := by rw [sum_add_distrib, ← sum_mul, h1, one_mul]

theorem acquittal_mean (h1 : ∑ s ∈ S, p s = 1) (φ : ℝ → ℝ) : ∑ s ∈ S, p s * acqV φ w K (n s) N = acqV φ w K (∑ s ∈ S, p s * n s) N := by
  have h := mean h1 (N * φ w) (φ (w - K) - φ w) n
  calc _ = ∑ s ∈ S, p s * (N * φ w + n s * (φ (w - K) - φ w)) := sum_congr rfl fun s _ => by unfold acqV; ring
    _ = _ := by rw [h]; unfold acqV; ring

theorem conviction_mean (h1 : ∑ s ∈ S, p s = 1) (φ : ℝ → ℝ) : ∑ s ∈ S, p s * convV φ w D K (ρ s) N = convV φ w D K (∑ s ∈ S, p s * ρ s) N := by
  have h := mean h1 (φ (w - D) + (N - 1) * φ w) (φ (w - K) - φ w) ρ
  calc _ = ∑ s ∈ S, p s * (φ (w - D) + (N - 1) * φ w + ρ s * (φ (w - K) - φ w)) := sum_congr rfl fun s _ => by unfold convV; ring
    _ = _ := by rw [h]; unfold convV; ring

theorem accuser_bears_iff (h1 : ∑ s ∈ S, p s = 1) (hp : ∀ s ∈ S, 0 ≤ p s) (hρ : ∀ s ∈ S, 0 ≤ ρ s) (hK : 0 < K) (hKD : K ≤ D) :
    (∀ φ, Chooser φ → ∑ s ∈ S, p s * convV φ w D K (ρ s) N ≤ ∑ s ∈ S, p s * acqV φ w K (n s) N) ↔ ∑ s ∈ S, p s * n s ≤ D / K + ∑ s ∈ S, p s * ρ s := by
  have hb : ∑ s ∈ S, p s * n s ≤ D / K + ∑ s ∈ S, p s * ρ s ↔ (∑ s ∈ S, p s * n s) * K ≤ D + (∑ s ∈ S, p s * ρ s) * K := by
    rw [← mul_le_mul_iff_of_pos_right hK, add_mul, div_mul_cancel₀ _ hK.ne']
  rw [hb]
  constructor
  · intro h
    by_contra h2
    have h3 := h id chooser_id
    rw [acquittal_mean h1, conviction_mean h1] at h3
    exact absurd (linear_iff.2 (not_le.1 h2)) (not_lt.2 h3)
  · intro h φ hφ
    rw [acquittal_mean h1, conviction_mean h1]
    exact acquit_all hφ hK hKD (sum_nonneg fun s hs => mul_nonneg (hp s hs) (hρ s hs)) h

theorem order_iff {P : ℝ} (hp : ∀ s ∈ S, 0 ≤ p s) (hρ : ∀ s ∈ S, 0 ≤ ρ s) (hK : 0 < K) (hP : 0 < P) (hP1 : P ≤ 1) :
    OrderConvicts w (K / P) K (∑ s ∈ S, p s * n s) (∑ s ∈ S, p s * ρ s) N ↔ 1 / P + ∑ s ∈ S, p s * ρ s < ∑ s ∈ S, p s * n s :=
  verdict_sized_iff hK hP hP1 (sum_nonneg fun s hs => mul_nonneg (hp s hs) (hρ s hs))

theorem shares (h1 : ∑ s ∈ S, p s = 1) : ∑ s ∈ S, p s * (v * (1 - a s)) = v * (1 - ∑ s ∈ S, p s * a s) := by
  rw [mul_sub, mul_one, mul_sum]
  calc _ = ∑ s ∈ S, (p s * v - v * (p s * a s)) := sum_congr rfl fun s _ => by ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul, h1, one_mul]

theorem even_doubt (hK : 0 < K) : (4 * (1 - (9 / 10 + 1 / 10) / 2) : ℝ) = 2 ∧ ¬ OrderConvicts w (K / (1 / 2)) K 2 0 N := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := (verdict_sized_iff hK (by norm_num) (by norm_num) le_rfl).1 h
  norm_num at this

end OneFact

section Holding

variable {ι : Type*} {P : Finset ι} {w c y t S H : ι → ℝ} {v b A : ℝ}

def place (w c : ι → ℝ) (i : ι × Bool) : ℝ := w i.1 * if i.2 then c i.1 else 1 - c i.1

def tried (y t S : ι → ℝ) (i : ι × Bool) : ℝ := y i.1 - t i.1 - if i.2 then S i.1 else 0

def held (y H : ι → ℝ) (i : ι × Bool) : ℝ := y i.1 - if i.2 then H i.1 else 0

theorem place_nonneg (hw : ∀ i ∈ P, 0 ≤ w i) (hc : ∀ i ∈ P, 0 ≤ c i ∧ c i ≤ 1) : ∀ i ∈ P ×ˢ (univ : Finset Bool), 0 ≤ place w c i := fun i hi => by
  have h := (mem_product.1 hi).1
  refine mul_nonneg (hw _ h) ?_
  split_ifs
  · exact (hc _ h).1
  · exact sub_nonneg.2 (hc _ h).2

theorem tried_le (ht : ∀ i ∈ P, 0 ≤ t i) (hH : ∀ i ∈ P, H i ≤ S i) : ∀ i ∈ P ×ˢ (univ : Finset Bool), tried y t S i ≤ held y H i := fun i hi => by
  have h := (mem_product.1 hi).1
  unfold tried held
  split_ifs
  · linarith [ht _ h, hH _ h]
  · linarith [ht _ h]

theorem hold_weak (hw : ∀ i ∈ P, 0 ≤ w i) (hc : ∀ i ∈ P, 0 ≤ c i ∧ c i ≤ 1) (ht : ∀ i ∈ P, 0 ≤ t i) (hH : ∀ i ∈ P, H i ≤ S i) :
    Weak (P ×ˢ univ) (place w c) (held y H) (tried y t S) := fun _ hφ =>
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (tried_le ht hH i hi)) (place_nonneg hw hc i hi)

theorem hold_sup (hw : ∀ i ∈ P, 0 ≤ w i) (hc : ∀ i ∈ P, 0 ≤ c i ∧ c i ≤ 1) (ht : ∀ i ∈ P, 0 ≤ t i) (hH : ∀ i ∈ P, H i ≤ S i) {j : ι} (hj : j ∈ P) (hwj : 0 < w j) (htj : 0 < t j) :
    Sup (P ×ˢ univ) (place w c) (held y H) (tried y t S) := by
  by_cases h : 0 < c j
  · refine sup_of_le (place_nonneg hw hc) (tried_le ht hH) (j := (j, true)) (mem_product.2 ⟨hj, mem_univ _⟩) ?_ ?_
    · simpa [place] using mul_pos hwj h
    · simp only [tried, held, ↓reduceIte]
      linarith [hH j hj]
  · refine sup_of_le (place_nonneg hw hc) (tried_le ht hH) (j := (j, false)) (mem_product.2 ⟨hj, mem_univ _⟩) ?_ ?_
    · have : c j = 0 := le_antisymm (not_lt.1 h) (hc j hj).1
      simpa [place, this] using hwj
    · simp only [tried, held]
      norm_num
      exact htj

def added (P : Finset ι) (w c t S H : ι → ℝ) : ℝ := ∑ i ∈ P, w i * (t i + c i * (S i - H i))

theorem prospect_iff : ∑ i ∈ P ×ˢ univ, place w c i * held y H i + v * (b - A) ≤ ∑ i ∈ P ×ˢ univ, place w c i * tried y t S i + v * b ↔ added P w c t S H ≤ v * A := by
  have e : ∑ i ∈ P ×ˢ univ, place w c i * held y H i - ∑ i ∈ P ×ˢ univ, place w c i * tried y t S i = added P w c t S H := by
    rw [sum_product, sum_product, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fintype.sum_bool, place, held, tried, ↓reduceIte]
    norm_num
    ring
  constructor <;> intro h <;> linarith

theorem added_nonneg (hw : ∀ i ∈ P, 0 ≤ w i) (hc : ∀ i ∈ P, 0 ≤ c i) (ht : ∀ i ∈ P, 0 ≤ t i) (hH : ∀ i ∈ P, H i ≤ S i) : 0 ≤ added P w c t S H :=
  sum_nonneg fun i hi => mul_nonneg (hw i hi) (add_nonneg (ht i hi) (mul_nonneg (hc i hi) (sub_nonneg.2 (hH i hi))))

end Holding

end Lex.DoubtInCourt
