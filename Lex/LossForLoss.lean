import Lex.FiniteLots
import Lex.DueProcess
import Lex.SmallTable

namespace Lex.LossForLoss

open Finset Contract FiniteLots

variable {p q a b c h : ℝ}

theorem loss_iff (hp : 0 < p) (hq : 0 ≤ q) (hc : 0 < c) (hh : 0 ≤ h) :
    (∀ φ, Chooser φ → p * (φ a - φ (a - c)) ≤ q * (φ b - φ (b - h))) ↔
      b - h ≤ a - c ∧ p * c ≤ q * h ∧ p * c ≤ q * (a - (b - h)) := by
  have hpc := mul_pos hp hc
  constructor
  · intro H
    have low : b - h ≤ a - c := by
      by_contra hlt
      rw [not_le] at hlt
      have h1 := H _ (chooser_min (min a (b - h)))
      have hk : a - c < min a (b - h) := lt_min (by linarith) hlt
      simp only [min_eq_right (min_le_left a (b - h)), min_eq_right (min_le_right a (b - h)), min_eq_left hk.le,
        min_eq_right ((min_le_right a (b - h)).trans (by linarith : b - h ≤ b)), sub_self, mul_zero] at h1
      linarith [mul_pos hp (sub_pos.2 hk)]
    refine ⟨low, by simpa using H id chooser_id, ?_⟩
    have h1 := H _ (chooser_min a)
    simp only [min_self, min_eq_left (by linarith : a - c ≤ a), min_eq_left (by linarith : b - h ≤ a)] at h1
    have h2 : q * (min b a - (b - h)) ≤ q * (a - (b - h)) :=
      mul_le_mul_of_nonneg_left (by linarith [min_le_right b a]) hq
    have e : p * (a - (a - c)) = p * c := by ring
    linarith
  · rintro ⟨h1, h2, h3⟩ φ hφ
    have hd : p * c ≤ q * (min a b - (b - h)) := by
      rcases le_total a b with e | e
      · rw [min_eq_left e]; exact h3
      · rw [min_eq_right e]; linarith [h2]
    have hd0 : 0 < min a b - (b - h) := by
      by_contra hc'
      linarith [mul_nonpos_of_nonneg_of_nonpos hq (not_lt.1 hc')]
    have hch := DueProcess.chord_le hφ (a := min a b) (c := min a b - (b - h)) (v := a) (h := c) hd0 hc
      (by linarith) (min_le_left _ _)
    rw [sub_sub_cancel] at hch
    have hmono : 0 ≤ φ b - φ (b - h) := sub_nonneg.2 (hφ.1 (by linarith))
    have h5 : φ (min a b) - φ (b - h) ≤ φ b - φ (b - h) := sub_le_sub_right (hφ.1 (min_le_right a b)) _
    have h6 : (min a b - (b - h)) * (p * (φ a - φ (a - c))) ≤ (min a b - (b - h)) * (q * (φ b - φ (b - h))) :=
      calc (min a b - (b - h)) * (p * (φ a - φ (a - c)))
          = p * ((min a b - (b - h)) * (φ a - φ (a - c))) := by ring
        _ ≤ p * (c * (φ b - φ (b - h))) := by
          refine mul_le_mul_of_nonneg_left (hch.trans (mul_le_mul_of_nonneg_left h5 hc.le)) hp.le
        _ = p * c * (φ b - φ (b - h)) := by ring
        _ ≤ q * (min a b - (b - h)) * (φ b - φ (b - h)) := mul_le_mul_of_nonneg_right hd hmono
        _ = _ := by ring
    exact le_of_mul_le_mul_left h6 hd0

theorem loss_sup_iff (hp : 0 < p) (hq : 0 ≤ q) (hc : 0 < c) (hh : 0 ≤ h) :
    ((∀ φ, Chooser φ → p * (φ a - φ (a - c)) ≤ q * (φ b - φ (b - h))) ∧
        ∃ φ, Chooser φ ∧ p * (φ a - φ (a - c)) < q * (φ b - φ (b - h))) ↔
      (b - h ≤ a - c ∧ p * c ≤ q * h ∧ p * c ≤ q * (a - (b - h))) ∧ ¬ (p = q ∧ a = b ∧ c = h) := by
  rw [loss_iff hp hq hc hh]
  refine and_congr_right fun ⟨h1, h2, h3⟩ => ?_
  have hpc := mul_pos hp hc
  have hq0 : 0 < q := hq.lt_of_ne fun e => by rw [← e, zero_mul] at h2; linarith
  have hh0 : 0 < h := hh.lt_of_ne fun e => by rw [← e, mul_zero] at h2; linarith
  constructor
  · rintro ⟨φ, -, hlt⟩ ⟨rfl, rfl, rfl⟩
    exact lt_irrefl _ hlt
  · intro hne
    rcases h2.lt_or_eq with hlt | heq
    · exact ⟨id, chooser_id, by simpa using hlt⟩
    have hab : b ≤ a := by
      have : 0 ≤ q * (a - b) := by have e : q * (a - (b - h)) = q * h + q * (a - b) := by ring
                                   linarith
      linarith [nonneg_of_mul_nonneg_right this hq0]
    rcases h1.lt_or_eq with hlow | hlow
    · refine ⟨_, chooser_min (a - c), ?_⟩
      rw [min_eq_right (by linarith : a - c ≤ a), min_self, sub_self, mul_zero, min_eq_left h1]
      exact mul_pos hq0 (sub_pos.2 (lt_min (by linarith) hlow))
    · rcases hab.lt_or_eq with hlt | he
      · refine ⟨_, chooser_min b, ?_⟩
        rw [min_eq_right hab, min_self, min_eq_left (by linarith : a - c ≤ b), min_eq_left (by linarith : b - h ≤ b),
            ← hlow]
        have hch : h < c := by linarith
        have hpq : p < q := by
          by_contra hge
          rw [not_lt] at hge
          have := mul_lt_mul_of_pos_left hch hq0
          linarith [mul_le_mul_of_nonneg_right hge hc.le]
        have : 0 < b - (b - h) := by linarith
        exact mul_lt_mul_of_pos_right hpq this
      · have hch : c = h := by linarith
        refine absurd ⟨?_, he.symm, hch⟩ hne
        rw [← hch] at heq
        exact mul_right_cancel₀ hc.ne' heq

theorem loss_iff_of_high (hp : 0 < p) (hq : 0 ≤ q) (hc : 0 < c) (hh : 0 ≤ h) (high : b ≤ a - c) :
    (∀ φ, Chooser φ → p * (φ a - φ (a - c)) ≤ q * (φ b - φ (b - h))) ↔ p * c ≤ q * h := by
  rw [loss_iff hp hq hc hh]
  refine ⟨fun H => H.2.1, fun H => ⟨by linarith, H, H.trans (mul_le_mul_of_nonneg_left (by linarith) hq)⟩⟩

theorem refused_of_low (hp : 0 < p) (hq : 0 ≤ q) (hc : 0 < c) (hh : 0 ≤ h) (low : a - c < b - h) :
    ¬ ∀ φ, Chooser φ → p * (φ a - φ (a - c)) ≤ q * (φ b - φ (b - h)) :=
  fun H => absurd ((loss_iff hp hq hc hh).1 H).1 (not_le.2 low)

theorem look_superior_iff {W : World} {C : Contract W} {look wait : C.Law}
    (hL : OnLots C (C.welfare look) (C.welfare wait) (univ : Finset (Fin 2)) ![p, q] ![a - c, b] ![a, b - h])
    (hp : 0 < p) (hq : 0 ≤ q) (hc : 0 < c) (hh : 0 ≤ h) :
    C.Superior look wait ↔ (b - h ≤ a - c ∧ p * c ≤ q * h ∧ p * c ≤ q * (a - (b - h))) ∧
      ¬ (p = q ∧ a = b ∧ c = h) := by
  rw [superior_iff hL, ← loss_sup_iff hp hq hc hh]
  unfold Sup Weak
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine and_congr (forall₂_congr fun φ _ => ?_) (exists_congr fun φ => and_congr_right fun _ => ?_)
  · constructor <;> intro H <;> linarith
  · constructor <;> intro H <;> linarith

example : ((∀ φ, Chooser φ → 1 * (φ 10 - φ (10 - 1)) ≤ 1 / 5 * (φ 6 - φ (6 - 8))) ∧
    ∃ φ, Chooser φ ∧ 1 * (φ 10 - φ (10 - 1)) < 1 / 5 * (φ 6 - φ (6 - 8))) :=
  (loss_sup_iff (p := 1) (q := 1 / 5) (a := 10) (b := 6) (c := 1) (h := 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 ⟨by norm_num, by norm_num⟩

example : ¬ ∀ φ, Chooser φ → 1 * (φ 10 - φ (10 - 1)) ≤ 1 / 10 * (φ 6 - φ (6 - 8)) := fun H =>
  absurd ((loss_iff (p := 1) (q := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1 H).2.1 (by norm_num)

example : ¬ ∀ φ, Chooser φ → 1 * (φ 3 - φ (3 - 5 / 4)) ≤ 1 / 5 * (φ 6 - φ (6 - 8)) := fun H =>
  absurd ((loss_iff (p := 1) (q := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1 H).2.2 (by norm_num)

example : (∀ φ, Chooser φ → 1 * (φ 10 - φ (10 - 1)) ≤ 1 / 8 * (φ 6 - φ (6 - 8))) ∧
    ¬ ∀ φ, Chooser φ → 1 * (φ 0 - φ (0 - 3)) ≤ 100 * (φ 6 - φ (6 - 8)) :=
  ⟨(loss_iff_of_high (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    refused_of_low (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

def exLook (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then 9 else 10) else if b = 1 then (if l then 6 else if s = 0 then -2 else 6) else 5

example : (SmallTable.mk exLook).Superior true false := by
  have hL : OnLots (SmallTable.mk exLook) ((SmallTable.mk exLook).welfare true) ((SmallTable.mk exLook).welfare false)
      (univ : Finset (Fin 2)) ![3, 1] ![10 - 1, 6] ![10, 6 - 8] := by
    refine ⟨fun _ => 1, fun _ φ => 2 * φ 6 + 9 * φ 5, Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ?_⟩⟩
    rw [SmallTable.valueP_eq, SmallTable.valueP_eq]
    show ∑ s : Fin 3, ∑ b : Fin 5, φ (exLook true s b) = _ ∧ ∑ s : Fin 3, ∑ b : Fin 5, φ (exLook false s b) = _
    constructor <;> simp [Fin.sum_univ_succ, exLook] <;> norm_num <;> ring
  exact (look_superior_iff hL (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

end Lex.LossForLoss
