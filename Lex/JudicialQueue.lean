import Mathlib

namespace Lex
namespace JudicialQueue

open Finset

def N : ℚ := 43 / 9

def D : ℚ := 14 / 3

def A : ℚ := 47 / 12

def B : ℚ := 143 / 36

def C : ℚ := N - D

def J : ℚ := B - A

theorem C_eq : C = 1 / 9 := by norm_num [C, N, D]
theorem J_eq : J = 1 / 18 := by norm_num [J, A, B]

def direct {n : ℕ} (P Q : Fin n → ℚ) (r : ℚ) (σ : Fin n → Bool) : ℚ :=
  (∑ k, P k * (if σ k then N else D + r)) - (∑ k, Q k * (if σ k then B else A)) - 3 / 4

def twiceAdv {n : ℕ} (P Q : Fin n → ℚ) (r : ℚ) (σ : Fin n → Bool) : ℚ :=
  r + ∑ k, (if σ k then (C - r) * P k - J * Q k else 0)

theorem twiceAdv_eq_direct {n : ℕ} (P Q : Fin n → ℚ) (hP : ∑ k, P k = 1) (hQ : ∑ k, Q k = 1) (r : ℚ)
    (σ : Fin n → Bool) : direct P Q r σ = twiceAdv P Q r σ := by
  have h1 : ∀ k, P k * (if σ k then N else D + r) = P k * (D + r) + (if σ k then (C - r) * P k else 0) := by
    intro k; simp only [C]; split_ifs <;> ring
  have h2 : ∀ k, Q k * (if σ k then B else A) = Q k * A + (if σ k then J * Q k else 0) := by
    intro k; simp only [J]; split_ifs <;> ring
  have h3 : ∀ k, (if σ k then (C - r) * P k - J * Q k else 0)
      = (if σ k then (C - r) * P k else 0) - (if σ k then J * Q k else 0) := by
    intro k; by_cases h : σ k <;> simp [h]
  simp only [direct, twiceAdv, h1, h2, h3, sum_add_distrib, sum_sub_distrib, ← sum_mul, hP, hQ]
  norm_num [D, A]
  ring

theorem twiceAdv_ge {n : ℕ} (P Q : Fin n → ℚ) (r : ℚ) (σ : Fin n → Bool) :
    r + ∑ k, min 0 ((C - r) * P k - J * Q k) ≤ twiceAdv P Q r σ := by
  unfold twiceAdv
  have : ∀ k, min 0 ((C - r) * P k - J * Q k) ≤ (if σ k then (C - r) * P k - J * Q k else 0) := by
    intro k; by_cases h : σ k <;> simp [h]
  linarith [sum_le_sum (fun k (_ : k ∈ (univ : Finset (Fin n))) => this k)]

theorem twiceAdv_worst {n : ℕ} (P Q : Fin n → ℚ) (r : ℚ) :
    twiceAdv P Q r (fun k => decide ((C - r) * P k - J * Q k < 0))
      = r + ∑ k, min 0 ((C - r) * P k - J * Q k) := by
  unfold twiceAdv
  congr 1
  refine sum_congr rfl (fun k _ => ?_)
  by_cases h : (C - r) * P k - J * Q k < 0
  · simp [h, min_eq_right h.le]
  · simp [h, min_eq_left (not_lt.mp h)]

def Pf : Fin 6 → ℚ := ![0, 1/4, 0, 1/4, 1/2, 0]
def Qf : Fin 6 → ℚ := ![1/4, 0, 1/4, 0, 0, 1/2]

def Pc : Fin 4 → ℚ := ![0, 1/4, 1/2, 1/4]
def Qc : Fin 4 → ℚ := ![1/4, 0, 1/4, 1/2]

def Pind : Fin 6 → ℚ := ![1/8, 0, 0, 1/8, 3/8, 3/8]
def Qind : Fin 6 → ℚ := ![0, 1/8, 1/8, 0, 3/8, 3/8]

theorem sums_one : (∑ k, Pf k = 1 ∧ ∑ k, Qf k = 1) ∧ (∑ k, Pc k = 1 ∧ ∑ k, Qc k = 1) ∧
    (∑ k, Pind k = 1 ∧ ∑ k, Qind k = 1) := by
  simp [Fin.sum_univ_succ, Pf, Qf, Pc, Qc, Pind, Qind]; norm_num

theorem full_adverse (r : ℚ) : twiceAdv Pf Qf r ![true, false, true, false, false, true] = r - 1 / 18 := by
  simp [twiceAdv, Fin.sum_univ_succ, Pf, Qf, J_eq]; ring

theorem full_safe (σ : Fin 6 → Bool) : 0 ≤ twiceAdv Pf Qf (1 / 18) σ := by
  refine le_trans ?_ (twiceAdv_ge Pf Qf _ σ)
  simp [Fin.sum_univ_succ, Pf, Qf, C_eq, J_eq]; norm_num [min_def]

theorem full_values :
    twiceAdv Pf Qf 0 ![true, false, true, false, false, true] / 2 = -1 / 36 ∧
    twiceAdv Pf Qf (1 / 72) ![true, false, true, false, false, true] / 2 = -1 / 48 := by
  rw [full_adverse, full_adverse]; norm_num

theorem coarse_adverse (r : ℚ) : twiceAdv Pc Qc r ![true, false, false, true] = 3 / 4 * r - 1 / 72 := by
  simp [twiceAdv, Fin.sum_univ_succ, Pc, Qc, C_eq, J_eq]; ring

theorem coarse_safe (σ : Fin 4 → Bool) : 0 ≤ twiceAdv Pc Qc (1 / 54) σ := by
  refine le_trans ?_ (twiceAdv_ge Pc Qc _ σ)
  simp [Fin.sum_univ_succ, Pc, Qc, C_eq, J_eq]; norm_num [min_def]

theorem indep_adverse (r : ℚ) : twiceAdv Pind Qind r ![false, true, true, false, false, false] = r - 1 / 72 := by
  simp [twiceAdv, Fin.sum_univ_succ, Pind, Qind, J_eq]; ring

theorem indep_safe (σ : Fin 6 → Bool) : 0 ≤ twiceAdv Pind Qind (1 / 72) σ := by
  refine le_trans ?_ (twiceAdv_ge Pind Qind _ σ)
  simp [Fin.sum_univ_succ, Pind, Qind, C_eq, J_eq]; norm_num [min_def]

theorem opening_game : (1 / 2 : ℚ) * 1 - 1 / 4 > 0 ∧ (1 / 2 : ℚ) * 1 - 3 / 4 = -1 / 4 ∧
    (1 / 2 : ℚ) * 2 - 3 / 4 = 1 / 4 := by norm_num

def G0 (y : ℚ) : ℚ := 3 / 4 * (1 - y / 2) * (5 / 4) - 3 / 4

def G1 (y : ℚ) : ℚ := 3 / 4 * (1 - y / 2) * (5 / 3) - 3 / 4

def GB (m : ℚ) : ℚ := 3 / 4 * (1 - m / 2) - 1 / 2

def BR (x G : ℚ) : Prop := 0 ≤ x ∧ x ≤ 1 ∧ (0 < x → 0 ≤ G) ∧ (x < 1 → G ≤ 0)

def IsEq (x0 x1 y : ℚ) : Prop := BR x0 (G0 y) ∧ BR x1 (G1 y) ∧ BR y (GB ((x0 + x1) / 2))

theorem mixed_equilibria_iff (x0 x1 y : ℚ) :
    IsEq x0 x1 y ↔ (x0 = 0 ∧ x1 = 0 ∧ y = 1) ∨ (x0 = 1 / 3 ∧ x1 = 1 ∧ y = 2 / 5) ∨ (x0 = 1 ∧ x1 = 1 ∧ y = 0) := by
  constructor
  · rintro ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, ⟨c0, c1, c2, c3⟩⟩
    simp only [G0, G1, GB] at *
    rcases lt_trichotomy y (2 / 5) with hy | hy | hy
    · have hx0 : x0 = 1 := by
        by_contra h; have := a3 (lt_of_le_of_ne a1 h); nlinarith
      have hx1 : x1 = 1 := by
        by_contra h; have := b3 (lt_of_le_of_ne b1 h); nlinarith
      subst hx0 hx1
      have : y = 0 := by
        by_contra h; have := c2 (lt_of_le_of_ne c0 (Ne.symm h)); norm_num at this
      exact Or.inr (Or.inr ⟨rfl, rfl, this⟩)
    · subst hy
      have hx1 : x1 = 1 := by
        by_contra h; have := b3 (lt_of_le_of_ne b1 h); norm_num at this
      subst hx1
      have h1 := c2 (by norm_num); have h2 := c3 (by norm_num)
      have : x0 = 1 / 3 := by linarith
      exact Or.inr (Or.inl ⟨this, rfl, rfl⟩)
    · have hx0 : x0 = 0 := by
        by_contra h; have := a2 (lt_of_le_of_ne a0 (Ne.symm h)); nlinarith
      subst hx0
      have hy1 : y = 1 := by
        by_contra h
        have hlt := c3 (lt_of_le_of_ne c1 h)
        nlinarith
      subst hy1
      have hx1 : x1 = 0 := by
        by_contra h; have := b2 (lt_of_le_of_ne b0 (Ne.symm h)); norm_num at this
      exact Or.inl ⟨rfl, hx1, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> intros <;> norm_num [G0, G1, GB] at *

def Pm : Fin 8 → ℚ := ![1/10, 0, 0, 3/10, 1/15, 1/5, 1/3, 0]
def Qm : Fin 8 → ℚ := ![0, 1/10, 3/10, 0, 1/5, 1/15, 0, 1/3]

theorem mixed_sums : ∑ k, Pm k = 1 ∧ ∑ k, Qm k = 1 := by
  simp [Fin.sum_univ_succ, Pm, Qm]; norm_num

theorem mixed_adverse (r : ℚ) :
    twiceAdv Pm Qm r ![false, true, true, false, true, false, false, true] = 14 / 15 * r - 2 / 45 := by
  simp [twiceAdv, Fin.sum_univ_succ, Pm, Qm, C_eq, J_eq]; ring

theorem mixed_safe (σ : Fin 8 → Bool) : 0 ≤ twiceAdv Pm Qm (1 / 21) σ := by
  refine le_trans ?_ (twiceAdv_ge Pm Qm _ σ)
  simp [Fin.sum_univ_succ, Pm, Qm, C_eq, J_eq]; norm_num [min_def]

theorem mixed_pure_only_fails :
    twiceAdv Pm Qm (1 / 24) ![false, true, true, false, true, false, false, true] / 2 = -1 / 360 := by
  rw [mixed_adverse]; norm_num

def Pp : Fin 6 → ℚ := ![3/8, 0, 0, 3/8, 1/8, 1/8]
def Qp : Fin 6 → ℚ := ![0, 3/8, 3/8, 0, 1/8, 1/8]

theorem pure_safe (σ : Fin 6 → Bool) : 0 ≤ twiceAdv Pp Qp (1 / 24) σ := by
  refine le_trans ?_ (twiceAdv_ge Pp Qp _ σ)
  simp [Fin.sum_univ_succ, Pp, Qp, C_eq, J_eq]; norm_num [min_def]

theorem affine_nonneg (a b t : ℚ) (h0 : 0 ≤ a) (h1 : 0 ≤ a + b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ a + b * t := by
  nlinarith

theorem bilinear_nonneg (a b c d x y : ℚ) (h00 : 0 ≤ a) (h10 : 0 ≤ a + b) (h01 : 0 ≤ a + c)
    (h11 : 0 ≤ a + b + c + d) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ a + b * x + c * y + d * x * y := by
  have e : a + b * x + c * y + d * x * y = (1 - x) * (1 - y) * a + x * (1 - y) * (a + b) + (1 - x) * y * (a + c)
      + x * y * (a + b + c + d) := by ring
  rw [e]
  have := mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)
  have := mul_nonneg hx0 (sub_nonneg.mpr hy1)
  have := mul_nonneg (sub_nonneg.mpr hx1) hy0
  have := mul_nonneg hx0 hy0
  positivity

theorem pair_ge (a b X Y : ℚ) :
    max a b / 2 * (X + Y) ≤ max (X * (a / 2)) (Y * (b / 2)) + max (X * (b / 2)) (Y * (a / 2)) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    have := le_max_right (X * (a / 2)) (Y * (b / 2))
    have := le_max_left (X * (b / 2)) (Y * (a / 2))
    linarith
  · rw [max_eq_left h]
    have := le_max_left (X * (a / 2)) (Y * (b / 2))
    have := le_max_right (X * (b / 2)) (Y * (a / 2))
    linarith

theorem width_bound {n : ℕ} (a b : Fin n → ℚ) (X Y η : ℚ)
    (h : ∑ k, (max (X * (a k / 2)) (Y * (b k / 2)) + max (X * (b k / 2)) (Y * (a k / 2))) ≤ C - 2 * η) :
    (X + Y) * (∑ k, max (a k) (b k) / 2) ≤ C - 2 * η := by
  rw [mul_sum]
  refine le_trans (sum_le_sum fun k _ => ?_) h
  rw [mul_comm]; exact pair_ge _ _ _ _

theorem identify_cap (X Y : ℚ) (h : (X + Y) * 1 ≤ C - 2 * (1 / 432)) : (X + Y) / 4 ≤ 23 / 864 := by
  rw [C_eq] at h; linarith

def Pd : Fin 6 → ℚ := ![1/3, 0, 0, 1/3, 1/6, 1/6]
def Qd : Fin 6 → ℚ := ![0, 1/3, 1/3, 0, 1/6, 1/6]

def slateAdv {n : ℕ} (P Q : Fin n → ℚ) (X Y : ℚ) (σ : Fin n → Bool) : ℚ :=
  C - ∑ k, (if σ k then Y * Q k else X * P k)

theorem plan_margin (σ : Fin 6 → Bool) : 1 / 432 ≤ slateAdv Pd Qd (5 / 72) (1 / 18) σ / 2 := by
  have hk : ∀ k, (if σ k then 1 / 18 * Qd k else 5 / 72 * Pd k) ≤ max (5 / 72 * Pd k) (1 / 18 * Qd k) := by
    intro k; by_cases h : σ k <;> simp [h]
  have hs := sum_le_sum (fun k (_ : k ∈ (univ : Finset (Fin 6))) => hk k)
  have hv : ∑ k, max (5 / 72 * Pd k) (1 / 18 * Qd k) = 23 / 216 := by
    simp [Fin.sum_univ_succ, Pd, Qd]; norm_num [max_def]
  unfold slateAdv; rw [C_eq]; linarith

theorem plan_attained : slateAdv Pd Qd (5 / 72) (1 / 18) ![false, true, true, false, false, false] / 2 = 1 / 432 := by
  simp [slateAdv, Fin.sum_univ_succ, Pd, Qd, C_eq]; norm_num

theorem plan_numbers : N - 5 / 72 = 113 / 24 ∧ (5 / 72 + 1 / 18 : ℚ) / 4 = 1 / 32 ∧
    (2 / 3 : ℚ) * 1 - 5 / 8 = 1 / 24 ∧ (2 / 3 : ℚ) * 2 - 5 / 8 = 17 / 24 ∧ (2 / 3 : ℚ) - 1 / 4 = 5 / 12 ∧
    (45 / 2 + 6 + 1 + 1 + 3 + 11 / 24 + 1 : ℚ) = 839 / 24 := by
  norm_num [N]

def served (pool : Bool) (a c : Fin 2) : Prop := ∀ f : Fin 2, f ≠ a → (f ≠ c ∨ pool = true)

instance (pool : Bool) (a c : Fin 2) : Decidable (served pool a c) := by unfold served; infer_instance

theorem each_alone : ∀ c : Fin 2, ∃ a, served false a c := by decide

theorem none_together : ¬ ∃ a : Fin 2, ∀ c, served false a c := by decide

theorem notice_reveals : ∀ a c : Fin 2, served false a c → a = c := by decide

theorem pool_fixed : ∀ c : Fin 2, served true 0 c := by decide

theorem selection_range (e : ℚ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) :
    1 / 10 ≤ 1 / 2 * (1 / 5) + e ∧ 1 / 2 * (1 / 5) + e ≤ 3 / 5 := by
  constructor <;> linarith

end JudicialQueue
end Lex
