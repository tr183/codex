import Mathlib

namespace NoChoiceCivCrim

def expected (π K c F : ℝ) : ℝ := π * (K + c * F)

noncomputable def threshold (G π K c : ℝ) : ℝ := (G / π - K) / c

def Deters : Bool → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | true, G, π, K, c, F => G ≤ expected π K c F
  | false, G, π, K, c, F => G < expected π K c F

section Indifferent

variable {G π K c : ℝ}

theorem deters_iff (hπ : 0 < π) (hc : 0 < c) {F : ℝ} : G ≤ expected π K c F ↔ threshold G π K c ≤ F := by
  unfold expected threshold
  rw [div_le_iff₀ hc, sub_le_iff_le_add, div_le_iff₀ hπ]
  constructor <;> intro h <;> linarith

theorem strictly_deters_iff (hπ : 0 < π) (hc : 0 < c) {F : ℝ} : G < expected π K c F ↔ threshold G π K c < F := by
  unfold expected threshold
  rw [div_lt_iff₀ hc, sub_lt_iff_lt_add, div_lt_iff₀ hπ]
  constructor <;> intro h <;> linarith

theorem deters_every_iff (hπ : 0 < π) (hc : 0 < c) {F : ℝ} :
    (∀ b, Deters b G π K c F) ↔ threshold G π K c < F := by
  constructor
  · intro h
    exact (strictly_deters_iff hπ hc).1 (h false)
  · intro h b
    cases b
    · exact (strictly_deters_iff hπ hc).2 h
    · exact (deters_iff hπ hc).2 h.le

theorem robust_least_unit (hπ : 0 < π) (hc : 0 < c) (h0 : 0 ≤ threshold G π K c) {u : ℝ} (hu : 0 < u) :
    IsLeast {k : ℕ | ∀ b, Deters b G π K c (u * k)} (⌊threshold G π K c / u⌋₊ + 1) := by
  have e : ∀ k : ℕ, (∀ b, Deters b G π K c (u * k)) ↔ threshold G π K c / u < k := fun k => by
    rw [deters_every_iff hπ hc, div_lt_iff₀ hu, mul_comm]
  refine ⟨?_, fun k hk => ?_⟩
  · show ∀ b, Deters b G π K c (u * ((⌊threshold G π K c / u⌋₊ + 1 : ℕ) : ℝ))
    exact (e _).2 (by push_cast; exact Nat.lt_floor_add_one _)
  · exact Nat.succ_le_of_lt ((Nat.floor_lt (div_nonneg h0 hu.le)).2 ((e k).1 hk))

theorem robust_at_multiple (hπ : 0 < π) (hc : 0 < c) {u : ℝ} (hu : 0 < u) {n : ℕ}
    (hn : threshold G π K c = u * n) :
    IsLeast {k : ℕ | ∀ b, Deters b G π K c (u * k)} (n + 1) ∧ Deters true G π K c (u * n) ∧
      ¬ Deters false G π K c (u * n) := by
  have h0 : 0 ≤ threshold G π K c := by rw [hn]; exact mul_nonneg hu.le (Nat.cast_nonneg n)
  have hd : threshold G π K c / u = n := by rw [hn]; field_simp
  have hl := robust_least_unit hπ hc h0 hu
  rw [hd, Nat.floor_natCast] at hl
  refine ⟨hl, ?_, ?_⟩
  · show G ≤ expected π K c (u * n)
    exact (deters_iff hπ hc).2 hn.le
  · show ¬ G < expected π K c (u * n)
    rw [strictly_deters_iff hπ hc, hn]
    exact lt_irrefl _

theorem example_401 : threshold 100 (1 / 5) 100 1 = 400 ∧
    IsLeast {k : ℕ | ∀ b, Deters b 100 (1 / 5) 100 1 (1 * k)} 401 := by
  have h : threshold 100 (1 / 5) 100 1 = 400 := by norm_num [threshold]
  refine ⟨h, ?_⟩
  have := (robust_at_multiple (G := 100) (π := 1 / 5) (K := 100) (c := 1) (by norm_num) (by norm_num) one_pos
    (n := 400) (by rw [h]; norm_num)).1
  simpa using this

end Indifferent

end NoChoiceCivCrim
