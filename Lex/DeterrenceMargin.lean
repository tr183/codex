import Mathlib

open Finset

namespace Lex.DeterrenceMargin

def expected (π K c F : ℝ) : ℝ := π * (K + c * F)

noncomputable def threshold (G π K c : ℝ) : ℝ := (G / π - K) / c

section Fine

variable {G π K c : ℝ}

theorem deters_iff (hπ : 0 < π) (hc : 0 < c) {F : ℝ} : G ≤ expected π K c F ↔ threshold G π K c ≤ F := by
  unfold expected threshold
  rw [div_le_iff₀ hc, sub_le_iff_le_add, div_le_iff₀ hπ]
  constructor <;> intro h <;> linarith

theorem strictly_deters_iff (hπ : 0 < π) (hc : 0 < c) {F : ℝ} : G < expected π K c F ↔ threshold G π K c < F := by
  unfold expected threshold
  rw [div_lt_iff₀ hc, sub_lt_iff_lt_add, div_lt_iff₀ hπ]
  constructor <;> intro h <;> linarith

theorem least_weak (hπ : 0 < π) (hc : 0 < c) :
    IsLeast {F : ℝ | 0 ≤ F ∧ G ≤ expected π K c F} (max 0 (threshold G π K c)) := by
  simp only [deters_iff hπ hc]
  exact ⟨⟨le_max_left _ _, le_max_right _ _⟩, fun F hF => max_le hF.1 hF.2⟩

theorem no_least_strict (hπ : 0 < π) (hc : 0 < c) (h0 : 0 ≤ threshold G π K c) :
    ¬ ∃ F, IsLeast {F : ℝ | 0 ≤ F ∧ G < expected π K c F} F := by
  simp only [strictly_deters_iff hπ hc]
  rintro ⟨F, ⟨-, hF⟩, hmin⟩
  have := hmin (show (threshold G π K c + F) / 2 ∈ _ from ⟨by linarith, by linarith⟩)
  linarith

theorem zero_least (hπ : 0 < π) (hc : 0 < c) (h0 : threshold G π K c < 0) :
    IsLeast {F : ℝ | 0 ≤ F ∧ G < expected π K c F} 0 := by
  simp only [strictly_deters_iff hπ hc]
  exact ⟨⟨le_rfl, h0⟩, fun F hF => hF.1⟩

theorem least_unit (hπ : 0 < π) (hc : 0 < c) (h0 : 0 ≤ threshold G π K c) {u : ℝ} (hu : 0 < u) :
    IsLeast {k : ℕ | G < expected π K c (u * k)} (⌊threshold G π K c / u⌋₊ + 1) := by
  simp only [strictly_deters_iff hπ hc]
  have e : ∀ k : ℕ, threshold G π K c < u * k ↔ threshold G π K c / u < k := fun k => by
    rw [div_lt_iff₀ hu, mul_comm]
  refine ⟨(e _).2 (by push_cast; exact Nat.lt_floor_add_one _), fun k hk => ?_⟩
  exact Nat.succ_le_of_lt ((Nat.floor_lt (div_nonneg h0 hu.le)).2 ((e k).1 hk))

theorem example_401 : threshold 100 (1 / 5) 100 1 = 400 ∧
    IsLeast {k : ℕ | (100 : ℝ) < expected (1 / 5) 100 1 (1 * k)} 401 := by
  have h : threshold 100 (1 / 5) 100 1 = 400 := by norm_num [threshold]
  refine ⟨h, ?_⟩
  have := least_unit (G := 100) (π := 1 / 5) (K := 100) (c := 1) (by norm_num) (by norm_num) (by rw [h]; norm_num)
    (u := 1) one_pos
  rw [h] at this
  norm_num at this ⊢
  exact this

theorem margin_robust {G₁ π₀ K₀ c₀ F η : ℝ} (hπ : 0 ≤ π₀) (hK : 0 ≤ K₀) (hc : 0 ≤ c₀) (hF : 0 ≤ F)
    (h : G₁ + η ≤ expected π₀ K₀ c₀ F) (hG : G ≤ G₁) (hπ' : π₀ ≤ π) (hK' : K₀ ≤ K) (hc' : c₀ ≤ c) :
    G + η ≤ expected π K c F := by
  have : expected π₀ K₀ c₀ F ≤ expected π K c F := by
    unfold expected
    have h1 : K₀ + c₀ * F ≤ K + c * F := add_le_add hK' (mul_le_mul_of_nonneg_right hc' hF)
    exact mul_le_mul hπ' h1 (by positivity) (hπ.trans hπ')
  linarith

theorem margin_suffices {d d' ε r : ℝ} (he : |d - d'| ≤ ε) (h : ε + r < d') : r < d := by
  linarith [(abs_le.1 he).1]

theorem cap_infeasible (hπ : 0 < π) (hc : 0 < c) {M : ℝ} (hM : M < threshold G π K c) :
    ¬ ∃ F ≤ M, G ≤ expected π K c F := by
  rintro ⟨F, hF, h⟩
  linarith [(deters_iff hπ hc).1 h]

end Fine

def Best {A : Type*} (u : A → ℝ) (a : A) : Prop := ∀ b, u b ≤ u a

theorem no_upward_displacement {A : Type*} {u d h : A → ℝ} (hd : ∀ a b, h a < h b → d a ≤ d b) {a b : A}
    (ha : Best u a) (hb : Best (fun x => u x - d x) b) : ∃ a', Best u a' ∧ h b ≤ h a' := by
  rcases le_or_gt (h b) (h a) with hle | hlt
  · exact ⟨a, ha, hle⟩
  · refine ⟨b, fun x => (ha x).trans ?_, le_rfl⟩
    have h1 : u a - d a ≤ u b - d b := hb a
    linarith [hd a b hlt]

theorem displacement_example : ∃ u d h : Bool → ℝ, (∀ a, Best u a → h a = 1) ∧
    ∀ a, Best (fun x => u x - d x) a → h a = 10 := by
  refine ⟨fun a => if a then 4 else 5, fun a => if a then 0 else 2, fun a => if a then 10 else 1, ?_, ?_⟩
  · intro a ha
    cases a
    · simp
    · have := ha false; norm_num at this
  · intro a ha
    cases a
    · have := ha true; norm_num at this
    · simp

theorem deal_iff {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → ℝ) :
    (∃ t : ι → ℝ, ∑ i, t i = 0 ∧ (∀ i, 0 ≤ g i + t i) ∧ ∃ i, 0 < g i + t i) ↔ 0 < ∑ i, g i := by
  constructor
  · rintro ⟨t, ht, h0, i, hi⟩
    have : 0 < ∑ i, (g i + t i) := Finset.sum_pos' (fun i _ => h0 i) ⟨i, mem_univ i, hi⟩
    rwa [Finset.sum_add_distrib, ht, add_zero] at this
  · intro h
    have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hp : 0 < (∑ i, g i) / Fintype.card ι := div_pos h hn
    refine ⟨fun i => (∑ i, g i) / Fintype.card ι - g i, ?_, fun i => by linarith, Classical.arbitrary ι, by linarith⟩
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring

theorem deal_checkers_iff {n : ℕ} (V : ℝ) (σ : Fin n → ℝ) :
    (∃ t : Option (Fin n) → ℝ, ∑ i, t i = 0 ∧ (∀ i, 0 ≤ (i.elim V fun j => -σ j) + t i) ∧
      ∃ i, 0 < (i.elim V fun j => -σ j) + t i) ↔ ∑ i, σ i < V := by
  rw [deal_iff fun i : Option (Fin n) => i.elim V fun j => -σ j, Fintype.sum_option]
  simp only [Option.elim, Finset.sum_neg_distrib]
  constructor <;> intro h <;> linarith

def coord (a b : Bool) : ℤ := if a = b then (if a then 2 else 0) else -1

theorem two_equilibria : (∀ a : Bool, ∀ b, b ≠ a → coord b a < coord a a) ∧ 1 < coord true true ∧
    coord false false < 1 := by decide

theorem counts_iff {q q' : ℝ} : q * (1 - q) = q' * (1 - q') ↔ q = q' ∨ q + q' = 1 := by
  rw [← sub_eq_zero, show q * (1 - q) - q' * (1 - q') = (q - q') * (1 - (q + q')) by ring, mul_eq_zero, sub_eq_zero,
    sub_eq_zero, eq_comm (a := (1 : ℝ))]

end Lex.DeterrenceMargin
