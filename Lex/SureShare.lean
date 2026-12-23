import Lex.FiniteLots
import Lex.Sustainable
import Lex.SmallTable

namespace Lex.SureShare

open Finset Contract FiniteLots

variable {W : World} {C : Contract W} {p q H r s B o T : ℝ} {law : ℝ → C.Law}

noncomputable def best (H r s B : ℝ) : ℝ := min B ((H - r) / (1 + s))

noncomputable def most (H r s B : ℝ) : ℝ := min (r + s * B) ((s * H + r) / (1 + s))

theorem best_level (hs : 0 < s) :
    min (H - best H r s B) (r + s * best H r s B) = most H r s B ∧ r + s * best H r s B = most H r s B := by
  have hd : 0 < 1 + s := by linarith
  have e : r + s * ((H - r) / (1 + s)) = (s * H + r) / (1 + s) := by field_simp; ring
  have e' : H - (H - r) / (1 + s) = (s * H + r) / (1 + s) := by field_simp; ring
  rcases le_total B ((H - r) / (1 + s)) with h | h
  · have h2 := mul_le_mul_of_nonneg_left h hs.le
    have b : best H r s B = B := min_eq_left h
    have m : most H r s B = r + s * B := min_eq_left (by linarith)
    rw [b, m]
    exact ⟨min_eq_right (by linarith), rfl⟩
  · have h2 := mul_le_mul_of_nonneg_left h hs.le
    have b : best H r s B = (H - r) / (1 + s) := min_eq_right h
    have m : most H r s B = (s * H + r) / (1 + s) := min_eq_right (by linarith)
    rw [b, m, e, e', min_self]
    exact ⟨rfl, rfl⟩

theorem lower (hs : 0 < s) (hT : T ≤ B) (hne : T ≠ best H r s B) : min (H - T) (r + s * T) < most H r s B := by
  have hd : 0 < 1 + s := by linarith
  have e' : H - (H - r) / (1 + s) = (s * H + r) / (1 + s) := by field_simp; ring
  rcases lt_or_gt_of_ne hne with h | h
  · refine (min_le_right _ _).trans_lt ?_
    rw [← (best_level (H := H) (r := r) (B := B) hs).2]
    linarith [mul_lt_mul_of_pos_left h hs]
  · have hb : best H r s B = (H - r) / (1 + s) := by
      unfold best at h ⊢
      rcases min_cases B ((H - r) / (1 + s)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h ⊢
      exact absurd h (not_lt.2 hT)
    refine (min_le_left _ _).trans_lt ?_
    rw [← (best_level (H := H) (r := r) (B := B) hs).2]
    rw [hb] at h ⊢
    have e : r + s * ((H - r) / (1 + s)) = (s * H + r) / (1 + s) := by field_simp; ring
    linarith

structure Transfers (C : Contract W) (law : ℝ → C.Law) (p q H r s B o : ℝ) : Prop where
  hp : 0 < p
  hq : 0 < q
  hs : 0 < s
  hr : r ≤ H
  hB : 0 ≤ B
  feasible : ∀ T ∈ Set.Icc 0 B, law T ∈ C.feasible
  lots : ∀ T ∈ Set.Icc 0 B, ∀ T' ∈ Set.Icc 0 B, OnLots C (C.welfare (law T)) (C.welfare (law T')) univ ![p, q]
    ![H - T, r + s * T] ![H - T', r + s * T']
  floor : ∀ T ∈ Set.Icc 0 B, ∀ t, Floor C t (law T) ↔ t ≤ min (min (H - T) (r + s * T)) o

theorem best_guarantee (K : Transfers C law p q H r s B o) :
    C.JustifiedWithin (law '' Set.Icc 0 B) (law (best H r s B)) ∧
      Floor C (min (most H r s B) o) (law (best H r s B)) ∧
      Sustainable.SustainableOn C (law '' Set.Icc 0 B) (min (most H r s B) o) := by
  have hs := K.hs
  have hm : best H r s B ∈ Set.Icc 0 B :=
    ⟨le_min K.hB (div_nonneg (sub_nonneg.2 K.hr) (by linarith)), min_le_left _ _⟩
  have hf : Floor C (min (most H r s B) o) (law (best H r s B)) := by
    rw [K.floor _ hm, (best_level hs).1]
  refine ⟨⟨K.feasible _ hm, ⟨_, hm, rfl⟩, ?_⟩, hf, ⟨_, ⟨_, hm, rfl⟩, hf⟩, ?_⟩
  · rintro _ - ⟨T, hT, rfl⟩ hsup
    rcases eq_or_ne T (best H r s B) with rfl | hne
    · exact superior_irrefl _ hsup
    have h := weak_iff_caps.1 ((superior_iff (K.lots T hT _ hm)).1 hsup).1 (most H r s B)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have b := best_level (H := H) (r := r) (B := B) hs
    have b1 : most H r s B ≤ H - best H r s B := b.1 ▸ min_le_left _ _
    rw [min_eq_right b1, min_eq_right b.2.ge] at h
    have hl := lower (H := H) (r := r) hs hT.2 hne
    have m1 := min_le_right (H - T) (most H r s B); have m1' := min_le_left (H - T) (most H r s B)
    have m2 := min_le_right (r + s * T) (most H r s B); have m2' := min_le_left (r + s * T) (most H r s B)
    rcases min_lt_iff.1 hl with h1 | h1
    · nlinarith [mul_lt_mul_of_pos_left (m1'.trans_lt h1) K.hp, mul_le_mul_of_nonneg_left m2 K.hq.le]
    · nlinarith [mul_lt_mul_of_pos_left (m2'.trans_lt h1) K.hq, mul_le_mul_of_nonneg_left m1 K.hp.le]
  · rintro _ ⟨T, hT, rfl⟩ t h
    rw [K.floor _ hT] at h
    refine h.trans (min_le_min_right _ ?_)
    rcases eq_or_ne T (best H r s B) with rfl | hne
    · exact (best_level hs).1.le
    · exact (lower hs hT.2 hne).le

namespace Example

open Checks.TwoOffices (world)

noncomputable def wH (T : ℝ) (_ : Fin 3) (b : Fin 5) : ℝ := if b = 0 then 10 - T else if b = 1 then 2 + 1 / 2 * T else 6

noncomputable abbrev cH : Contract world := SmallTable.mk wH

theorem transfers : Transfers cH (fun T => T) 3 3 10 2 (1 / 2) 10 6 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ _ => Set.mem_univ _, fun T _ T' _ => ?_,
    fun T _ t => ⟨fun h => ?_, fun h s b => ?_⟩⟩
  · have key : ∀ T, ∀ n φ, valueP cH n φ (cH.welfare T) =
        1 * ∑ i, ![(3 : ℝ), 3] i * φ (![10 - T, 2 + 1 / 2 * T] i) + 9 * φ 6 := by
      intro T n φ
      have h : valueP cH n φ (wH T) = _ := SmallTable.valueP_eq n φ (wH T)
      refine h.trans ?_
      simp only [Fin.sum_univ_three, Fin.sum_univ_five, Fin.sum_univ_two]
      simp [wH]; ring
    exact ⟨fun _ => 1, fun _ φ => 9 * φ 6, Filter.Eventually.of_forall fun n => ⟨one_pos, fun φ => ⟨key T n φ, key T' n φ⟩⟩⟩
  · have a0 : t ≤ wH T 0 0 := h (0 : Fin 3) (0 : Fin 5)
    have a1 : t ≤ wH T 0 1 := h (0 : Fin 3) (1 : Fin 5)
    have a2 : t ≤ wH T 0 2 := h (0 : Fin 3) (2 : Fin 5)
    exact le_min (le_min (by simpa [wH] using a0) (by simpa [wH] using a1)) (by simpa [wH] using a2)
  · obtain ⟨h', h3⟩ := le_min_iff.1 h
    obtain ⟨h4, h5⟩ := le_min_iff.1 h'
    show t ≤ wH T s b
    unfold wH; split_ifs <;> assumption

theorem fourteen_thirds : cH.JustifiedWithin (Set.Icc 0 10) (16 / 3 : ℝ) ∧
    Sustainable.SustainableOn cH (Set.Icc (0 : ℝ) 10) (14 / 3) ∧ (1 / 2 * 10 : ℝ) / (1 + 1 / 2) = 10 / 3 := by
  obtain ⟨h1, -, h2⟩ := best_guarantee transfers
  have e1 : best 10 2 (1 / 2) 10 = 16 / 3 := by unfold best; norm_num
  have e2 : min (most 10 2 (1 / 2) 10) 6 = 14 / 3 := by unfold most; norm_num
  have hS : ((fun T => T : ℝ → cH.Law) '' Set.Icc 0 10) = Set.Icc (0 : ℝ) 10 := Set.image_id' _
  rw [hS, e1] at h1; rw [hS, e2] at h2
  exact ⟨h1, h2, by norm_num⟩

end Example

end Lex.SureShare
