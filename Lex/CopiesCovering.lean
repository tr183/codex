import Mathlib

open Finset

namespace Lex
namespace CopiesCovering

variable {Cell El : Type*} [Fintype Cell] [Fintype El] [DecidableEq Cell]

noncomputable def share (s : ℝ) (E : El → Finset Cell) (a : Cell → ℕ) (e : El) : ℝ :=
  s * (∑ c ∈ E e, (a c : ℝ)) / ∑ c, (a c : ℝ)

def Carries (s : ℝ) (m : El → ℝ) (E : El → Finset Cell) (n : Cell → ℕ) : Prop :=
  ∃ k : Cell → ℕ, ∀ e, m e < share s E (fun c => n c + k c) e

def CoversBelow (s : ℝ) (m : El → ℝ) (E : El → Finset Cell) : Prop :=
  ∃ y : Cell → ℝ, (∀ c, 0 ≤ y c) ∧ (∀ e, m e ≤ ∑ c ∈ E e, y c) ∧ ∑ c, y c < s

omit [DecidableEq Cell] in

theorem coversBelow_of_carries {s : ℝ} {m : El → ℝ} {E : El → Finset Cell} {n : Cell → ℕ} (hs : 0 < s)
    (hm : ∀ e, 0 ≤ m e) (h : Carries s m E n) : CoversBelow s m E := by
  obtain ⟨k, hk⟩ := h
  set a : Cell → ℝ := fun c => ((n c + k c : ℕ) : ℝ) with ha
  set T : ℝ := ∑ c, a c with hT
  rcases isEmpty_or_nonempty El with hEl | hEl
  · exact ⟨fun _ => 0, fun _ => le_rfl, fun e => (IsEmpty.false e).elim, by simpa using hs⟩
  obtain ⟨e₀⟩ := hEl
  have ha0 : ∀ c, 0 ≤ a c := fun c => Nat.cast_nonneg _
  have hshare : ∀ e, share s E (fun c => n c + k c) e = s * (∑ c ∈ E e, a c) / T := fun e => rfl
  have hTpos : 0 < T := by
    rcases (sum_nonneg fun c _ => ha0 c : 0 ≤ T).eq_or_lt with h0 | h0
    · have := hk e₀
      rw [hshare, show T = 0 from h0.symm, div_zero] at this
      linarith [hm e₀]
    · exact h0
  have hpos : ∀ e, 0 < s * (∑ c ∈ E e, a c) / T := fun e => by
    have := hk e; rw [hshare] at this; linarith [hm e]
  set q : El → ℝ := fun e => m e / (s * (∑ c ∈ E e, a c) / T) with hq
  obtain ⟨e₁, -, he₁⟩ := Finset.exists_max_image Finset.univ q ⟨e₀, Finset.mem_univ _⟩
  set r := q e₁ with hr
  have hr1 : r < 1 := by
    have := hk e₁; rw [hshare] at this
    exact (div_lt_one (hpos e₁)).2 this
  have hr0 : 0 ≤ r := div_nonneg (hm e₁) (hpos e₁).le
  refine ⟨fun c => r * (s * a c / T), fun c => ?_, fun e => ?_, ?_⟩
  · exact mul_nonneg hr0 (div_nonneg (mul_nonneg hs.le (ha0 c)) hTpos.le)
  · have hsum : ∑ c ∈ E e, r * (s * a c / T) = r * (s * (∑ c ∈ E e, a c) / T) := by
      rw [← mul_sum]; congr 1; rw [mul_sum, sum_div]
    rw [hsum]
    have hle : q e ≤ r := he₁ e (Finset.mem_univ _)
    have := (div_le_iff₀ (hpos e)).1 hle
    linarith
  · have htot : ∑ c, r * (s * a c / T) = r * s := by
      rw [← mul_sum, ← sum_div, ← mul_sum, ← hT, mul_div_assoc, div_self hTpos.ne', mul_one]
    rw [htot]
    nlinarith

omit [Fintype El] in

theorem carries_of_coversBelow {s : ℝ} {m : El → ℝ} {E : El → Finset Cell} (n : Cell → ℕ) (hs : 0 < s)
    (hE : ∀ e, (E e).Nonempty) (h : CoversBelow s m E) : Carries s m E n := by
  obtain ⟨y, hy0, hyE, hyS⟩ := h
  rcases isEmpty_or_nonempty El with hEl | hEl
  · exact ⟨fun _ => 0, fun e => (IsEmpty.false e).elim⟩
  obtain ⟨e₀⟩ := hEl
  obtain ⟨c₀, -⟩ := hE e₀
  set nC : ℝ := (Fintype.card Cell : ℝ) with hnC
  have hnC1 : 1 ≤ nC := by
    rw [hnC]; exact Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨c₀⟩)
  set Y := ∑ c, y c with hY
  set δ : ℝ := (s - Y) / (2 * nC) with hδ
  have hδpos : 0 < δ := div_pos (by linarith) (by linarith)
  set w : Cell → ℝ := fun c => (y c + δ) / s with hw
  have hw0 : ∀ c, 0 ≤ w c := fun c => div_nonneg (by linarith [hy0 c]) hs.le
  have hWsum : ∑ c, w c = (Y + nC * δ) / s := by
    simp only [hw]
    rw [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hnCδ : nC * δ = (s - Y) / 2 := by
    have : nC ≠ 0 := by linarith
    rw [hδ]; field_simp
  have hW1 : ∑ c, w c < 1 := by
    rw [hWsum, div_lt_one hs, hnCδ]; linarith
  set N : ℝ := ∑ c, (n c : ℝ) with hN
  obtain ⟨T, hT⟩ := exists_nat_ge ((N + nC) / (1 - ∑ c, w c))
  have hTW : N + nC ≤ (T : ℝ) * (1 - ∑ c, w c) := (div_le_iff₀ (by linarith)).1 hT
  have hN0 : 0 ≤ N := sum_nonneg fun c _ => Nat.cast_nonneg _
  have hTpos : (0 : ℝ) < T := by
    by_contra h0
    have : (T : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
    rw [this, zero_mul] at hTW; linarith
  set ka : Cell → ℕ := fun c => ⌈w c * T⌉₊ with hka
  set S : ℕ := ∑ c, (n c + ka c) with hS
  have hSle : S ≤ T := by
    have h1 : (S : ℝ) ≤ N + ∑ c, (w c * T + 1) := by
      rw [hS, Nat.cast_sum, hN]
      simp only [Nat.cast_add]
      rw [sum_add_distrib]
      refine add_le_add le_rfl (sum_le_sum fun c _ => ?_)
      exact (Nat.ceil_lt_add_one (mul_nonneg (hw0 c) (Nat.cast_nonneg _))).le
    have h2 : ∑ c, (w c * T + 1) = (∑ c, w c) * T + nC := by
      rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [h2] at h1
    have : (S : ℝ) ≤ T := by nlinarith
    exact_mod_cast this
  refine ⟨fun c => ka c + if c = c₀ then T - S else 0, fun e => ?_⟩
  have htot : ∑ c, (((n c + (ka c + if c = c₀ then T - S else 0) : ℕ)) : ℝ) = T := by
    have : ∑ c, (n c + (ka c + if c = c₀ then T - S else 0)) = T := by
      have e1 : ∑ c, (n c + (ka c + if c = c₀ then T - S else 0)) =
          S + ∑ c, (if c = c₀ then T - S else 0) := by
        rw [hS, ← sum_add_distrib]; exact sum_congr rfl fun c _ => by ring
      rw [e1, sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      omega
    exact_mod_cast this
  show m e < s * (∑ c ∈ E e, (((n c + (ka c + if c = c₀ then T - S else 0) : ℕ)) : ℝ)) /
    ∑ c, (((n c + (ka c + if c = c₀ then T - S else 0) : ℕ)) : ℝ)
  rw [htot]
  have hlow : ∑ c ∈ E e, w c * T ≤
      ∑ c ∈ E e, (((n c + (ka c + if c = c₀ then T - S else 0) : ℕ)) : ℝ) := by
    refine sum_le_sum fun c _ => ?_
    have h1 : w c * T ≤ (ka c : ℝ) := Nat.le_ceil _
    have h2 : (ka c : ℝ) ≤ (((n c + (ka c + if c = c₀ then T - S else 0) : ℕ)) : ℝ) := by
      exact_mod_cast (by omega : ka c ≤ n c + (ka c + if c = c₀ then T - S else 0))
    linarith
  have hz : m e < s * ∑ c ∈ E e, w c := by
    have e1 : s * ∑ c ∈ E e, w c = ∑ c ∈ E e, y c + (E e).card * δ := by
      rw [hw, mul_sum]
      have : ∀ c ∈ E e, s * ((y c + δ) / s) = y c + δ := fun c _ => by field_simp
      rw [sum_congr rfl this, sum_add_distrib, sum_const, nsmul_eq_mul]
    rw [e1]
    have hc : (1 : ℝ) ≤ (E e).card := by exact_mod_cast (hE e).card_pos
    nlinarith [hyE e]
  rw [lt_div_iff₀ hTpos]
  have : s * (∑ c ∈ E e, w c) * T ≤ s * ∑ c ∈ E e, (((n c + (ka c + if c = c₀ then T - S else 0) : ℕ)) : ℝ) := by
    rw [mul_assoc, sum_mul]; exact mul_le_mul_of_nonneg_left hlow hs.le
  nlinarith

theorem carries_iff_covers {s : ℝ} {m : El → ℝ} {E : El → Finset Cell} (n : Cell → ℕ) (hs : 0 < s)
    (hm : ∀ e, 0 ≤ m e) (hE : ∀ e, (E e).Nonempty) : Carries s m E n ↔ CoversBelow s m E :=
  ⟨coversBelow_of_carries hs hm, carries_of_coversBelow n hs hE⟩

def pairs (e : Fin 3) : Finset (Fin 3) := {e, e + 1}

theorem triangle_not_carried (n : Fin 3 → ℕ) : ¬ Carries 1 (fun _ => (7 / 10 : ℝ)) pairs n := by
  intro h
  obtain ⟨y, -, hyE, hyS⟩ := coversBelow_of_carries one_pos (fun _ => by norm_num) h
  have h0 := hyE 0
  have h1 := hyE 1
  have h2 := hyE 2
  simp only [pairs] at h0 h1 h2
  rw [Finset.sum_pair (by decide)] at h0 h1 h2
  rw [Fin.sum_univ_three] at hyS
  norm_num at h0 h1 h2
  linarith

end CopiesCovering
end Lex
