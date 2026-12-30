import Lex.ForceOnTheEvidence

namespace Lex.TwoMeans

open Finset FiniteLots ForceFormula ForceOnTheEvidence

variable {A f m q r u y : ℝ}

def cases (q r u : ℝ) : Fin 3 → ℝ := ![q * (1 - r), 1 - q, q * u]

def graver (y f : ℝ) : Fin 3 → ℝ := ![y, y - f, y - f]

def milder (y A m : ℝ) : Fin 3 → ℝ := ![y - A, y - m, y - m]

theorem total_iff : ∑ i, cases q r u i * graver y f i ≤ ∑ i, cases q r u i * milder y A m i ↔ q * (1 - r) * A ≤ (f - m) * (1 - q + q * u) := by
  simp only [Fin.sum_univ_three, cases, graver, milder, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> intro h <;> linarith

theorem worth_sub : worth A f f u q - worth (r * A) m m u q = q * (1 - r) * A - (f - m) * (1 - q + q * u) := by
  unfold worth
  ring

theorem as_pair (x x' z z' : ℝ) : Weak univ (cases q r u) ![x, z, z] ![x', z', z'] ↔ Weak univ ![1 - q + q * u, q * (1 - r)] ![z, x] ![z', x'] := by
  refine forall₂_congr fun φ _ => ?_
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, cases, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> intro h <;> linarith

theorem milder_iff (h0 : 0 ≤ q) (hr : r ≤ 1) (hA : 0 ≤ A) (hAf : A ≤ f) (hm0 : 0 ≤ m) (hm : m ≤ f) (hu : 0 ≤ 1 - q + q * u) :
    Weak univ (cases q r u) (milder y A m) (graver y f) ↔ q * (1 - r) * A ≤ (f - m) * (1 - q + q * u) := by
  refine ⟨fun h => total_iff.1 h.mean, fun h => ?_⟩
  have hk : 0 ≤ q * (1 - r) := mul_nonneg h0 (sub_nonneg.2 hr)
  show Weak univ (cases q r u) ![y - A, y - m, y - m] ![y, y - f, y - f]
  rw [as_pair]
  rcases (mul_nonneg hk hA).eq_or_lt with h1 | h1
  · intro φ hφ
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have a := mul_le_mul_of_nonneg_left (hφ.1 (show y - f ≤ y - m by linarith)) hu
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · rw [h2]
      linarith
    · rw [h2, sub_zero]
      linarith
  · have hk' : 0 < q * (1 - r) := pos_of_mul_pos_left h1 hA
    have hA' : 0 < A := pos_of_mul_pos_right h1 hk
    have h2 := h1.trans_le h
    have hfm : 0 < f - m := pos_of_mul_pos_left h2 hu
    have hs : 0 < 1 - q + q * u := pos_of_mul_pos_right h2 hfm.le
    refine (trade_weak hs hk' (show y - f < y - m by linarith) (show y - A < y by linarith)).2 ⟨by linarith, ?_⟩
    rw [min_eq_left (show y - m ≤ y by linarith)]
    linarith

theorem milder_sup (h0 : 0 ≤ q) (hr : r ≤ 1) (hA : 0 ≤ A) (hAf : A ≤ f) (hm0 : 0 ≤ m) (hm : m ≤ f) (hu : 0 ≤ 1 - q + q * u) (h : q * (1 - r) * A < (f - m) * (1 - q + q * u)) :
    Sup univ (cases q r u) (milder y A m) (graver y f) :=
  sup_of_mean ((milder_iff h0 hr hA hAf hm0 hm hu).2 h.le) (by
    simp only [Fin.sum_univ_three, cases, graver, milder, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith)

theorem graver_iff (hk : 0 < q * (1 - r)) (hA : 0 < A) (hm0 : 0 ≤ m) (hm : m < f) (hu : 0 < 1 - q + q * u) :
    Weak univ (cases q r u) (graver y f) (milder y A m) ↔ f ≤ A ∧ (f - m) * (1 - q + q * u) ≤ q * (1 - r) * (A - m) := by
  have e : Weak univ ![1 - q + q * u, q * (1 - r)] ![y - f, y] ![y - m, y - A] ↔ Weak univ ![q * (1 - r), 1 - q + q * u] ![y, y - f] ![y - A, y - m] := by
    refine forall₂_congr fun φ _ => ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_comm, add_comm (_ * φ (y - f))]
  show Weak univ (cases q r u) ![y, y - f, y - f] ![y - A, y - m, y - m] ↔ _
  rw [as_pair, e, trade_weak hk hu (show y - A < y by linarith) (show y - f < y - m by linarith), min_eq_right (show y - m ≤ y by linarith)]
  refine and_congr ⟨fun h => by linarith, fun h => by linarith⟩ ?_
  constructor <;> intro h <;> linarith

theorem belief_iff (h : 0 < (f - m) * (1 - u) + (1 - r) * A) : q * (1 - r) * A ≤ (f - m) * (1 - q + q * u) ↔ q ≤ (f - m) / ((f - m) * (1 - u) + (1 - r) * A) := by
  rw [le_div_iff₀ h]
  constructor <;> intro h <;> linarith

theorem nine_in_ten (h0 : 0 ≤ q) (h1 : q ≤ 1) (hu : 1 / 50 ≤ u) (hm0 : 0 ≤ m) (hm : 10 * m ≤ shot) :
    (∀ A ∈ ({561 / 17791, 35 / 1000} : Set ℝ), q * (1 - 9 / 10) * A < (shot - m) * (1 - q + q * u) ∧ Sup univ (cases q (9 / 10) u) (milder y A m) (graver y shot)) ∧
    (shot - m) * (1 - 1 + 1 * 0) < 1 * (1 - 9 / 10) * (561 / 17791 : ℝ) := by
  have hs : (0 : ℝ) < shot ∧ 9 / 10 * shot ≤ shot - m := by
    norm_num [shot] at hm ⊢
    linarith
  have hq : q * (1 / 50) ≤ q * u := mul_le_mul_of_nonneg_left hu h0
  have key : ∀ A ∈ ({561 / 17791, 35 / 1000} : Set ℝ), 0 < A ∧ A ≤ shot ∧ q * (1 - 9 / 10) * A < (shot - m) * (1 - q + q * u) := fun A hA => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    have h2 : (9 / 10 * shot) * (1 - q + q * (1 / 50)) ≤ (shot - m) * (1 - q + q * u) :=
      mul_le_mul hs.2 (by linarith) (by linarith) (by norm_num [shot] at hs ⊢; linarith)
    refine ⟨by rcases hA with rfl | rfl <;> norm_num, by rcases hA with rfl | rfl <;> norm_num [shot], lt_of_lt_of_le ?_ h2⟩
    rcases hA with rfl | rfl <;> norm_num [shot] <;> linarith
  refine ⟨fun A hA => ?_, by norm_num⟩
  obtain ⟨a, b, c⟩ := key A hA
  exact ⟨c, milder_sup h0 (by norm_num) a.le b hm0 (by norm_num [shot] at hs ⊢; linarith) (by linarith) c⟩

theorem one_in_fifty : ∀ x ∈ ({(561 / 17791, 89), (35 / 1000, 88), (16 / 300, 82)} : Set (ℝ × ℝ)), x.2 / 100 < Defences.handBelief shot (x.1 - 1 / 50 * shot) ∧ Defences.handBelief shot (x.1 - 1 / 50 * shot) < (x.2 + 1) / 100 := by
  unfold Defences.handBelief
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num [shot]

end Lex.TwoMeans
