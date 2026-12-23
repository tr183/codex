import Lex.AmountDue
import Lex.MovePair

namespace Lex.WiderPayers

open Finset FiniteLots

section Wider

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ}

theorem share_le {a b c d k : ℝ} (hab : a < b) (hcd : c < d) (h1 : b ≤ d) (h2 : a ≤ c) :
    (min d k - min c k) * (b - a) ≤ (min b k - min a k) * (d - c) := by
  rcases min_cases a k with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases min_cases b k with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
    rcases min_cases c k with ⟨e3, f3⟩ | ⟨e3, f3⟩ <;> rcases min_cases d k with ⟨e4, f4⟩ | ⟨e4, f4⟩ <;> rw [e1, e2, e3, e4]
  all_goals first
    | linarith
    | nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1), mul_pos (sub_pos.2 hab) (sub_pos.2 hcd)]

theorem wider_weak (hw : ∀ i ∈ P, 0 ≤ w i)
    (hsep : ∀ i ∈ P, y i < x i → ∀ j ∈ P, x j < y j → x i ≤ y j ∧ y i ≤ x j)
    (ht : ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i) : Weak P w x y := by
  classical
  refine weak_iff_caps.2 fun k => ?_

  obtain ⟨θ, h0, hg, hl⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ (∀ i ∈ P, y i < x i → θ * (x i - y i) ≤ min (x i) k - min (y i) k) ∧
      ∀ j ∈ P, x j < y j → min (y j) k - min (x j) k ≤ θ * (y j - x j) := by
    rcases (P.filter fun j => x j < y j).eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, fun i _ h => by rw [zero_mul]; exact sub_nonneg.2 (min_le_min_right k h.le),
        fun j hj h => absurd (mem_filter.2 ⟨hj, h⟩) (by rw [he]; exact notMem_empty _)⟩
    · obtain ⟨j, hj, hmax⟩ := exists_max_image _ (fun j => (min (y j) k - min (x j) k) / (y j - x j)) hne
      rw [mem_filter] at hj
      have hd := sub_pos.2 hj.2
      refine ⟨_, div_nonneg (sub_nonneg.2 (min_le_min_right k hj.2.le)) hd.le, fun i hi h => ?_, fun j' hj' h => ?_⟩
      · rw [div_mul_eq_mul_div, div_le_iff₀ hd]
        exact share_le h hj.2 (hsep i hi h j hj.1 hj.2).1 (hsep i hi h j hj.1 hj.2).2
      · rw [← div_le_iff₀ (sub_pos.2 h)]; exact hmax j' (mem_filter.2 ⟨hj', h⟩)
  have key : ∑ i ∈ P, θ * (w i * x i - w i * y i) ≤ ∑ i ∈ P, (w i * min (x i) k - w i * min (y i) k) := by
    refine sum_le_sum fun i hi => ?_
    have hwi := hw i hi
    rcases lt_trichotomy (y i) (x i) with h | h | h
    · nlinarith [mul_le_mul_of_nonneg_left (hg i hi h) hwi]
    · rw [h]; simp
    · nlinarith [mul_le_mul_of_nonneg_left (hl i hi h) hwi]
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib] at key
  nlinarith [mul_nonneg h0 (sub_nonneg.2 ht)]

theorem wider_sup (hw : ∀ i ∈ P, 0 ≤ w i)
    (hsep : ∀ i ∈ P, y i < x i → ∀ j ∈ P, x j < y j → x i ≤ y j ∧ y i ≤ x j)
    (ht : ∑ i ∈ P, w i * y i < ∑ i ∈ P, w i * x i) : Sup P w x y :=
  ⟨wider_weak hw hsep ht.le, id, chooser_id, ht⟩

theorem wider_sup_or_same (hw : ∀ i ∈ P, 0 ≤ w i)
    (hsep : ∀ i ∈ P, y i < x i → ∀ j ∈ P, x j < y j → x i ≤ y j ∧ y i ≤ x j)
    (ht : ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i) : Sup P w x y ∨ (Weak P w x y ∧ Weak P w y x) := by
  have h := wider_weak hw hsep ht
  by_cases hs : Sup P w x y
  · exact Or.inl hs
  · exact Or.inr ⟨h, fun φ hφ => not_lt.1 fun hlt => hs ⟨h, φ, hφ, hlt⟩⟩

theorem exchange (a b : ℝ) : ¬ Sup univ ![1, 1] ![b, a] ![a, b] ∧ ¬ Sup univ ![1, 1] ![a, b] ![b, a] := by
  constructor <;> rintro ⟨-, φ, -, h⟩ <;> simp [Fin.sum_univ_two] at h <;> linarith

theorem without_sup (hw : ∀ i ∈ P, 0 ≤ w i) (hlow : ∀ i ∈ P, y i < x i → ∀ j ∈ P, x j < y j → y j ≤ y i)
    (ht : ∑ i ∈ P, w i * x i ≤ ∑ i ∈ P, w i * y i) (hc : ∃ j ∈ P, 0 < w j ∧ x j < y j) : Sup P w y x := by
  classical
  obtain ⟨j₀, hj₀, hw₀, h₀⟩ := hc
  obtain ⟨j, hj, hmax⟩ := exists_max_image (P.filter fun j => x j < y j) y ⟨j₀, mem_filter.2 ⟨hj₀, h₀⟩⟩
  rw [mem_filter] at hj
  exact AmountDue.sup_of_separated (m := y j) hw (fun i hi h => hlow i hi h j hj.1 hj.2)
    (fun i hi h => hmax i (mem_filter.2 ⟨hi, h⟩)) ht ⟨j₀, hj₀, hw₀, h₀⟩

theorem short_split (hw : ∀ i ∈ P, 0 ≤ w i) (ht : ∑ i ∈ P, w i * x i < ∑ i ∈ P, w i * y i) {i : ι} (hi : i ∈ P) (hwi : 0 < w i)
    (hgi : y i < x i) (hlow : ∀ j ∈ P, x j < y j → y i < x j) : ¬ Sup P w x y ∧ ¬ Sup P w y x := by
  classical
  refine ⟨fun h => absurd h.1.mean (not_le.2 ht), fun h => ?_⟩
  obtain ⟨m, hm, hlm⟩ : ∃ m, y i < m ∧ ∀ j ∈ P, x j < y j → m ≤ x j := by
    rcases (P.filter fun j => x j < y j).eq_empty_or_nonempty with he | hne
    · exact ⟨y i + 1, by linarith, fun j hj h => absurd (mem_filter.2 ⟨hj, h⟩) (by rw [he]; exact notMem_empty _)⟩
    · obtain ⟨j, hj, hmin⟩ := exists_min_image _ x hne
      rw [mem_filter] at hj
      exact ⟨x j, hlow j hj.1 hj.2, fun j' hj' h => hmin j' (mem_filter.2 ⟨hj', h⟩)⟩
  refine absurd (weak_iff_caps.1 h.1 m) (not_le.2 (sum_lt_sum (fun j hj => ?_) ⟨i, hi, ?_⟩))
  · refine mul_le_mul_of_nonneg_left ?_ (hw j hj)
    rcases le_or_gt (y j) (x j) with h1 | h1
    · exact min_le_min_right _ h1
    · rw [min_eq_right (hlm j hj h1)]; exact min_le_right _ _
  · refine mul_lt_mul_of_pos_left ?_ hwi
    rw [min_eq_left hm.le]; exact lt_min hgi hm

end Wider

section Adaptation

variable {P Q z h y k : ℝ}

theorem duty_equal (hP : 0 < P) (hk : 0 < k) (hgt : k < h) :
    (Sup univ ![P, P] ![z + h, y - k] ![z, y] ↔ z ≤ y - k) ∧ ¬ Sup univ ![P, P] ![z, y] ![z + h, y - k] := by
  refine ⟨?_, fun hs => ?_⟩
  · rw [MovePair.move_sup_iff hP hP (hk.trans hgt) hk]
    constructor
    · rintro ⟨⟨-, -, h3⟩, -⟩; linarith
    · intro h3
      exact ⟨⟨by nlinarith, by nlinarith, by linarith⟩, fun hc => absurd hc.2.1 hgt.ne'⟩
  · have := hs.1.mean
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    nlinarith

theorem level_equal (hP : 0 < P) (hk : 0 < k) :
    (Sup univ ![P, P] ![z + k, y - k] ![z, y] ↔ z < y - k) ∧ (Sup univ ![P, P] ![z, y] ![z + k, y - k] ↔ y - k < z) := by
  constructor
  · rw [MovePair.move_sup_iff hP hP hk hk]
    constructor
    · rintro ⟨⟨-, -, h3⟩, h4⟩
      exact lt_of_le_of_ne (by linarith) fun h5 => h4 ⟨rfl, rfl, by linarith⟩
    · intro h3; exact ⟨⟨le_rfl, by nlinarith, by linarith⟩, fun h4 => by linarith [h4.2.2]⟩
  · have h := MovePair.move_sup_iff (P := P) (Q := P) (z := y - k) (h := k) (y := z + k) (k := k) hP hP hk hk
    rw [sub_add_cancel, add_sub_cancel_right] at h
    rw [LevelRange.sup_swap, h]
    constructor
    · rintro ⟨⟨-, -, h3⟩, h4⟩
      exact lt_of_le_of_ne (by linarith) fun h5 => h4 ⟨rfl, rfl, by linarith⟩
    · intro h3; exact ⟨⟨le_rfl, by nlinarith, by linarith⟩, fun h4 => by linarith [h4.2.2]⟩

theorem duty_heavier (hP : 0 < P) (hPQ : P < Q) (hh : 0 < h) (hk : 0 < k) (hge : Q * k ≤ P * h) :
    Sup univ ![P, Q] ![z + h, y - k] ![z, y] ↔ Q * k / P ≤ y - z := by
  rw [MovePair.move_sup_iff hP (hP.trans hPQ) hh hk, div_le_iff₀ hP]
  constructor
  · rintro ⟨⟨-, h2, -⟩, -⟩; linarith
  · intro h2
    exact ⟨⟨hge, by linarith, le_of_mul_le_mul_left (by nlinarith : P * k ≤ P * (y - z)) hP⟩, fun h3 => hPQ.ne h3.1⟩

theorem none_heavier (hP : 0 < P) (hPQ : P < Q) (hh : 0 < h) (hk : 0 < k) (hge : Q * k ≤ P * h) :
    Sup univ ![P, Q] ![z, y] ![z + h, y - k] ↔ P * h = Q * k ∧ y - k ≤ z := by
  have hs := MovePair.move_sup_iff (P := Q) (Q := P) (z := y - k) (h := k) (y := z + h) (k := h) (hP.trans hPQ) hP hk hh
  rw [sub_add_cancel, add_sub_cancel_right] at hs
  rw [LevelRange.sup_swap, hs]
  constructor
  · rintro ⟨⟨h1, -, h3⟩, -⟩; exact ⟨le_antisymm h1 hge, by linarith⟩
  · rintro ⟨h1, h2⟩
    have h4 : k < h := by
      by_contra hc
      nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) hP.le]
    exact ⟨⟨h1.le, by nlinarith, by linarith⟩, fun h3 => hPQ.ne h3.1.symm⟩

end Adaptation

end Lex.WiderPayers
