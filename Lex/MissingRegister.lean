import Mathlib

namespace Lex.MissingRegister

abbrev History (ι : Type*) := Finset ι → ℕ

def observe {ι : Type*} (h : History ι) : {s : Finset ι // s.Nonempty} → ℕ := fun s => h s.1

def setUnseen {ι : Type*} [DecidableEq ι] (h : History ι) (u : ℕ) : History ι :=
  Function.update h ∅ u

theorem observe_setUnseen {ι : Type*} [DecidableEq ι] (h : History ι) (u : ℕ) :
    observe (setUnseen h u) = observe h := by
  funext s
  simp only [observe, setUnseen]
  rw [Function.update_of_ne]
  exact s.2.ne_empty

def total {ι : Type*} [Fintype ι] (h : History ι) : ℕ := ∑ s : Finset ι, h s

theorem total_setUnseen {ι : Type*} [Fintype ι] [DecidableEq ι] (h : History ι) (u : ℕ) :
    total (setUnseen h u) + h ∅ = total h + u := by
  classical
  unfold total setUnseen
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))]
  have : ∑ x ∈ Finset.univ.erase (∅ : Finset ι), Function.update h ∅ u x
      = ∑ x ∈ Finset.univ.erase (∅ : Finset ι), h x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, Function.update_self]
  omega

theorem no_bound_from_records {ι : Type*} [Fintype ι] [DecidableEq ι] (h : History ι) (N : ℕ) :
    ∃ h' : History ι, observe h' = observe h ∧ N < total h' := by
  refine ⟨setUnseen h (N + 1 + h ∅), observe_setUnseen _ _, ?_⟩
  have := total_setUnseen h (N + 1 + h ∅)
  omega

theorem complete_not_shown {ι : Type*} [Fintype ι] [DecidableEq ι] (h : History ι) :
    observe (setUnseen h (h ∅ + 1)) = observe h ∧
      total (setUnseen h (h ∅ + 1)) = total h + 1 := by
  refine ⟨observe_setUnseen _ _, ?_⟩
  have := total_setUnseen h (h ∅ + 1)
  omega

theorem band_example (u : ℕ) :
    ((1 / 2 : ℚ) * 20 * 10 ≤ 80 * (u : ℚ) ∧ 80 * (u : ℚ) ≤ 2 * 20 * 10) ↔ 2 ≤ u ∧ u ≤ 5 := by
  constructor
  · rintro ⟨h1, h2⟩
    have a : (5 : ℚ) / 4 ≤ u := by linarith
    have b : (u : ℚ) ≤ 5 := by linarith
    have b' : u ≤ 5 := by exact_mod_cast b
    have a' : 1 < u := by
      have : (1 : ℚ) < u := by linarith
      exact_mod_cast this
    omega
  · rintro ⟨h1, h2⟩
    have a : (2 : ℚ) ≤ u := by exact_mod_cast h1
    have b : (u : ℚ) ≤ 5 := by exact_mod_cast h2
    constructor <;> linarith

theorem three_equalities_one (n111 n110 n101 n100 n011 n010 n001 u : ℚ) :
    ((n111 * n001 * n100 * n010 = n110 * u * n101 * n011) ↔
        (n111 * n100 * n010 * n001 = n110 * n101 * n011 * u)) ∧
    ((n111 * n010 * n100 * n001 = n101 * u * n110 * n011) ↔
        (n111 * n100 * n010 * n001 = n110 * n101 * n011 * u)) ∧
    ((n111 * n100 * n010 * n001 = n011 * u * n110 * n101) ↔
        (n111 * n100 * n010 * n001 = n110 * n101 * n011 * u)) := by
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith

def netSuppress (r : ℚ) : ℚ := 7 / 8 - r
def netDivert : ℚ := 1 / 4

theorem displacement :
    netSuppress (1 / 2) > netDivert ∧ netSuppress (1 / 2) > 0 ∧
      netDivert > netSuppress (3 / 4) ∧ netDivert > 0 := by
  unfold netSuppress netDivert; norm_num

theorem deter_iff (h e y : ℚ) (hh : 0 < h) (he1 : e < 1) :
    (1 / 4 - h * y ≤ -1 / 16 ∧ 7 / 8 - h * (e + (1 - e) * y) ≤ -1 / 16) ↔
      max (5 / (16 * h)) ((15 / (16 * h) - e) / (1 - e)) ≤ y := by
  have h1e : 0 < 1 - e := by linarith
  have h16 : 0 < 16 * h := by positivity
  have k1 : (1 / 4 - h * y ≤ -1 / 16) ↔ 5 / (16 * h) ≤ y := by
    rw [div_le_iff₀ h16]; constructor <;> intro <;> linarith
  have k2 : (7 / 8 - h * (e + (1 - e) * y) ≤ -1 / 16) ↔ (15 / (16 * h) - e) / (1 - e) ≤ y := by
    rw [div_le_iff₀ h1e]
    have k3 : 15 / (16 * h) - e ≤ y * (1 - e) ↔ 15 ≤ (y * (1 - e) + e) * (16 * h) := by
      rw [← div_le_iff₀ h16]; constructor <;> intro <;> linarith
    rw [k3]; constructor <;> intro <;> nlinarith
  rw [max_le_iff, k1, k2]

theorem common_fate :
    (9 / 20 : ℚ) * 40 / 95 + (11 / 20) * 45 / 95 = 9 / 20 ∧ (1 : ℚ) - 9 / 20 = 11 / 20 := by norm_num

theorem group_escape_le {Ω : Type*} [Fintype Ω] (w : Ω → ℚ) (hw : ∀ ω, 0 ≤ w ω)
    (all one : Ω → Prop) [DecidablePred all] [DecidablePred one] (himp : ∀ ω, all ω → one ω) :
    ∑ ω ∈ Finset.univ.filter all, w ω ≤ ∑ ω ∈ Finset.univ.filter one, w ω := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact himp ω
  · intro ω _ _; exact hw ω

theorem fixed_group_45 :
    ((Nat.choose 55 5 : ℚ) / Nat.choose 100 5 < 1 / 20) ∧
      ((1 : ℚ) / 20 < (Nat.choose 56 5 : ℚ) / Nat.choose 100 5) := by
  simp only [Nat.choose_eq_factorial_div_factorial (by norm_num : 5 ≤ 55),
    Nat.choose_eq_factorial_div_factorial (by norm_num : 5 ≤ 56),
    Nat.choose_eq_factorial_div_factorial (by norm_num : 5 ≤ 100)]
  norm_num [Nat.factorial]

theorem lambda_le_half (X Y lam : ℚ) (hY : 0 ≤ Y) (h1 : 29 / 216 ≤ X + Y) (h2 : Y ≤ 1 / 18)
    (h3 : X + lam * Y ≤ 23 / 216) : lam ≤ 1 / 2 := by
  by_contra hc
  rw [not_le] at hc
  rcases hY.lt_or_eq with hp | h0
  · nlinarith [mul_pos (sub_pos.2 hc) hp]
  · subst h0; simp at h3; linarith

theorem lambda_half_attained :
    (29 / 216 : ℚ) ≤ 17 / 216 + 1 / 18 ∧ (1 / 18 : ℚ) ≤ 17 / 216 ∧
      (17 / 216 : ℚ) + 1 / 2 * (1 / 18) ≤ 23 / 216 := by norm_num

end Lex.MissingRegister
