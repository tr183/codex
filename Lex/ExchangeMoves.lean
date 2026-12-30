import Lex.FiniteLots

namespace Lex.ExchangeMoves

open Finset Contract FiniteLots

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ}

theorem exchange_weak (hw : ∀ i ∈ P, 0 ≤ w i)
    (hx : ∀ i ∈ P, ∀ j ∈ P, y i < x i → x j < y j → y i ≤ x j ∧ x i ≤ y j)
    (hm : ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i) : Weak P w x y := by
  classical
  intro φ hφ
  have hmd : 0 ≤ ∑ i ∈ P, w i * (x i - y i) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; linarith

  suffices h : ∃ s : ℝ, 0 ≤ s ∧ ∀ i ∈ P, s * (x i - y i) ≤ φ (x i) - φ (y i) by
    obtain ⟨s, hs, h⟩ := h
    have h1 : s * ∑ i ∈ P, w i * (x i - y i) ≤ ∑ i ∈ P, w i * (φ (x i) - φ (y i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      nlinarith [mul_le_mul_of_nonneg_left (h i hi) (hw i hi)]
    have h2 := mul_nonneg hs hmd
    simp only [mul_sub, Finset.sum_sub_distrib] at h1 h2
    linarith
  by_cases hg : ∃ i ∈ P, y i < x i
  · by_cases hl : ∃ j ∈ P, x j < y j
    · obtain ⟨g, hg1, hg2⟩ := (P.filter fun i => y i < x i).exists_max_image y
        (by obtain ⟨i, hi, h⟩ := hg; exact ⟨i, mem_filter.2 ⟨hi, h⟩⟩)
      obtain ⟨l, hl1, hl2⟩ := (P.filter fun j => x j < y j).exists_min_image y
        (by obtain ⟨i, hi, h⟩ := hl; exact ⟨i, mem_filter.2 ⟨hi, h⟩⟩)
      rw [mem_filter] at hg1 hl1
      have hab : y g < y l := hg1.2.trans_le (hx g hg1.1 l hl1.1 hg1.2 hl1.2).2
      have hd : 0 < y l - y g := sub_pos.2 hab
      refine ⟨(φ (y l) - φ (y g)) / (y l - y g), div_nonneg (sub_nonneg.2 (hφ.1 hab.le)) hd.le, fun i hi => ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      rcases lt_trichotomy (y i) (x i) with h | h | h
      · exact Chooser.secant_le' hφ h.le hab.le (hg2 i (mem_filter.2 ⟨hi, h⟩)) (hx i hi l hl1.1 h hl1.2).2
      · rw [h]; simp
      · have := Chooser.secant_le' hφ hab.le h.le (hx g hg1.1 i hi hg1.2 h).1 (hl2 i (mem_filter.2 ⟨hi, h⟩))
        linarith
    ·
      push Not at hl
      exact ⟨0, le_rfl, fun i hi => by rw [zero_mul]; exact sub_nonneg.2 (hφ.1 (hl i hi))⟩
  ·
    push Not at hg
    by_cases hl : ∃ j ∈ P, x j < y j
    · obtain ⟨l, hl1, hl2⟩ := (P.filter fun j => x j < y j).exists_min_image x
        (by obtain ⟨i, hi, h⟩ := hl; exact ⟨i, mem_filter.2 ⟨hi, h⟩⟩)
      rw [mem_filter] at hl1
      refine ⟨φ (x l) - φ (x l - 1), sub_nonneg.2 (hφ.1 (by linarith)), fun i hi => ?_⟩
      rcases (hg i hi).lt_or_eq with h | h
      · have := Chooser.secant_le' hφ (by linarith : x l - 1 ≤ x l) h.le
          (by linarith [hl2 i (mem_filter.2 ⟨hi, h⟩)]) ((hl2 i (mem_filter.2 ⟨hi, h⟩)).trans h.le)
        linarith
      · rw [h]; simp
    · push Not at hl
      exact ⟨0, le_rfl, fun i hi => by rw [zero_mul]; exact sub_nonneg.2 (hφ.1 (hl i hi))⟩

theorem exchange_sup (hw : ∀ i ∈ P, 0 ≤ w i)
    (hx : ∀ i ∈ P, ∀ j ∈ P, y i < x i → x j < y j → y i ≤ x j ∧ x i ≤ y j)
    (hm : ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i)
    (hs : ∑ i ∈ P, w i * y i < ∑ i ∈ P, w i * x i ∨
      ∃ i ∈ P, 0 < w i ∧ y i < x i ∧ ∀ j ∈ P, x j < y j → y i < x j) : Sup P w x y := by
  classical
  refine ⟨exchange_weak hw hx hm, ?_⟩
  rcases hs with hs | ⟨i, hi, hwi, hyx, hlo⟩
  · exact ⟨id, chooser_id, hs⟩

  obtain ⟨c, hc1, hc2, hc3⟩ : ∃ c, y i < c ∧ c ≤ x i ∧ ∀ j ∈ P, x j < y j → c ≤ x j := by
    by_cases hl : ∃ j ∈ P, x j < y j
    · obtain ⟨l, hl1, hl2⟩ := (P.filter fun j => x j < y j).exists_min_image x
        (by obtain ⟨i, hi, h⟩ := hl; exact ⟨i, mem_filter.2 ⟨hi, h⟩⟩)
      rw [mem_filter] at hl1
      exact ⟨min (x i) (x l), lt_min hyx (hlo l hl1.1 hl1.2), min_le_left _ _, fun j hj h =>
        (min_le_right _ _).trans (hl2 j (mem_filter.2 ⟨hj, h⟩))⟩
    · push Not at hl
      exact ⟨x i, hyx, le_rfl, fun j hj h => absurd h (not_lt.2 (hl j hj))⟩
  refine ⟨fun z => min z c, chooser_min c, Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left ?_ (hw j hj))
    ⟨i, hi, mul_lt_mul_of_pos_left ?_ hwi⟩⟩
  · rcases le_or_gt (y j) (x j) with h | h
    · exact min_le_min_right c h
    · have := hc3 j hj h
      show min (y j) c ≤ min (x j) c
      rw [min_eq_right this]; exact min_le_right _ _
  · show min (y i) c < min (x i) c
    rw [min_eq_right hc2, min_eq_left hc1.le]; exact hc1

section Spare

variable {κ : Type*} {Q : Finset κ} {v Y c : κ → ℝ} {s q D a : ℝ}

theorem le_of_spare (hs : 0 < s) (hq1 : q ≤ 1) (hD : 0 ≤ D) (hv : ∀ j ∈ Q, s ≤ v j) (hc : ∀ j ∈ Q, 0 ≤ c j)
    (hm : ∑ j ∈ Q, v j * c j ≤ s * q * D) {j : κ} (hj : j ∈ Q) : c j ≤ D := by
  have h1 := Finset.single_le_sum (f := fun j => v j * c j) (fun i hi => mul_nonneg (hs.le.trans (hv i hi)) (hc i hi)) hj
  have h2 := mul_le_mul_of_nonneg_right (hv j hj) (hc j hj)
  have h3 : s * q * D ≤ s * D := by nlinarith [mul_nonneg hs.le hD]
  exact le_of_mul_le_mul_left (h2.trans (h1.trans (hm.trans h3))) hs

theorem spare_weak (hs : 0 < s) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hD : 0 ≤ D) (hv : ∀ j ∈ Q, s ≤ v j) (hc : ∀ j ∈ Q, 0 ≤ c j)
    (hY : ∀ j ∈ Q, a ≤ Y j) (hm : ∑ j ∈ Q, v j * c j ≤ s * q * D) :
    Weak (insertNone Q) (fun o => o.elim (s * q) v) (fun o => o.elim a fun j => Y j - c j)
      (fun o => o.elim (a - D) Y) := by
  refine exchange_weak ?_ ?_ ?_
  · rintro (_ | j) hj
    · exact mul_nonneg hs.le hq
    · exact hs.le.trans (hv j (some_mem_insertNone.1 hj))
  · rintro (_ | i) hi (_ | j) hj hg hl
    · simp only [Option.elim] at hg hl; linarith
    · have hj' := some_mem_insertNone.1 hj
      exact ⟨by simp only [Option.elim]; linarith [hY j hj', le_of_spare hs hq1 hD hv hc hm hj'], hY j hj'⟩
    · have := hc i (some_mem_insertNone.1 hi)
      simp only [Option.elim] at hg; linarith
    · have := hc i (some_mem_insertNone.1 hi)
      simp only [Option.elim] at hg; linarith
  · rw [sum_insertNone, sum_insertNone]
    simp only [Option.elim, mul_sub, Finset.sum_sub_distrib]
    linarith

theorem spare_sup (hs : 0 < s) (hq : 0 < q) (hq1 : q ≤ 1) (hD : 0 < D) (hv : ∀ j ∈ Q, s ≤ v j) (hc : ∀ j ∈ Q, 0 ≤ c j)
    (hY : ∀ j ∈ Q, a ≤ Y j) (hm : ∑ j ∈ Q, v j * c j ≤ s * q * D)
    (h : q < 1 ∨ ∑ j ∈ Q, v j * c j < s * q * D ∨ ∀ j ∈ Q, a < Y j) :
    Sup (insertNone Q) (fun o => o.elim (s * q) v) (fun o => o.elim a fun j => Y j - c j)
      (fun o => o.elim (a - D) Y) := by
  have hW := spare_weak (a := a) hs hq.le hq1 hD.le hv hc hY hm
  by_cases ht : ∑ j ∈ Q, v j * c j < s * q * D
  · refine ⟨hW, id, chooser_id, ?_⟩
    rw [sum_insertNone, sum_insertNone]
    simp only [Option.elim, id, mul_sub, Finset.sum_sub_distrib]
    linarith
  · refine exchange_sup ?_ ?_ hW.mean (Or.inr ⟨none, none_mem_insertNone, mul_pos hs hq, by simp only [Option.elim]; linarith,
      ?_⟩)
    · rintro (_ | j) hj
      · exact (mul_pos hs hq).le
      · exact hs.le.trans (hv j (some_mem_insertNone.1 hj))
    · rintro (_ | i) hi (_ | j) hj hg hl
      · simp only [Option.elim] at hg hl; linarith
      · have hj' := some_mem_insertNone.1 hj
        exact ⟨by simp only [Option.elim]; linarith [hY j hj', le_of_spare hs hq1 hD.le hv hc hm hj'], hY j hj'⟩
      · have := hc i (some_mem_insertNone.1 hi)
        simp only [Option.elim] at hg; linarith
      · have := hc i (some_mem_insertNone.1 hi)
        simp only [Option.elim] at hg; linarith
    · rintro (_ | j) hj hl
      · simp only [Option.elim] at hl; linarith
      have hj' := some_mem_insertNone.1 hj
      simp only [Option.elim]
      rcases h with h | h | h
      ·
        have h1 := Finset.single_le_sum (f := fun j => v j * c j)
          (fun i hi => mul_nonneg (hs.le.trans (hv i hi)) (hc i hi)) hj'
        have h2 : s * c j ≤ s * (q * D) := by
          have := mul_le_mul_of_nonneg_right (hv j hj') (hc j hj')
          have h1' : v j * c j ≤ s * q * D := h1.trans hm
          linarith [mul_assoc s q D]
        have h3 := le_of_mul_le_mul_left h2 hs
        nlinarith [hY j hj']
      · exact absurd h ht
      · linarith [h j hj', le_of_spare hs hq1 hD.le hv hc hm hj']

end Spare

section Band

variable {s t f p f' p' : ℝ}

theorem band_weak_iff (hs : 0 < s) (ht : 0 < t) (h : f ≤ p) (h' : f' ≤ p') :
    Weak Finset.univ ![s, t] ![f', p'] ![f, p] ↔ f ≤ f' ∧ s * f + t * p ≤ s * f' + t * p' := by
  constructor
  · intro hW
    have h1 := weak_iff_caps.1 hW f
    have h2 := hW.mean
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, min_self, min_eq_right h] at h1 h2
    refine ⟨?_, h2⟩
    by_contra hn
    push Not at hn
    rw [min_eq_left hn.le] at h1
    nlinarith [mul_lt_mul_of_pos_left hn hs, mul_le_mul_of_nonneg_left (min_le_right p' f) ht.le]
  · rintro ⟨h1, h2⟩
    refine exchange_weak (fun i _ => by fin_cases i <;> simp [hs.le, ht.le]) ?_
      (by simpa [Fin.sum_univ_two] using h2)
    intro i _ j _ hg hl
    fin_cases i <;> fin_cases j <;> simp at hg hl ⊢ <;> constructor <;> linarith

theorem band_sup_iff (hs : 0 < s) (ht : 0 < t) (h : f ≤ p) (h' : f' ≤ p') :
    Sup Finset.univ ![s, t] ![f', p'] ![f, p] ↔
      (f ≤ f' ∧ s * f + t * p ≤ s * f' + t * p') ∧ (f < f' ∨ s * f + t * p < s * f' + t * p') := by
  rw [← band_weak_iff hs ht h h']
  constructor
  · intro hS
    refine ⟨hS.1, ?_⟩
    by_contra hn
    push Not at hn
    obtain ⟨h1, h2⟩ := (band_weak_iff hs ht h h').1 hS.1
    have e1 : f = f' := le_antisymm h1 hn.1
    subst e1
    have e2 : p = p' := mul_left_cancel₀ ht.ne' (by linarith [hn.2])
    subst e2
    exact not_sup_self hS
  · rintro ⟨hW, h1 | h1⟩
    · by_cases h2 : s * f + t * p < s * f' + t * p'
      · exact ⟨hW, id, chooser_id, by simpa [Fin.sum_univ_two] using h2⟩
      refine ⟨hW, fun z => min z f', chooser_min f', ?_⟩
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, min_self, min_eq_right h', min_eq_left h1.le]
      nlinarith [mul_lt_mul_of_pos_left h1 hs, mul_le_mul_of_nonneg_left (min_le_right p f') ht.le]
    · exact ⟨hW, id, chooser_id, by simpa [Fin.sum_univ_two] using h1⟩

theorem band_highest_total {κ : Type*} {M : Finset κ} (hM : M.Nonempty) {f p : κ → ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : ∀ m ∈ M, f m ≤ p m) : ∃ m ∈ M, (∀ n ∈ M, s * f n + t * p n ≤ s * f m + t * p m) ∧
      ∀ n ∈ M, ¬ Sup Finset.univ ![s, t] ![f n, p n] ![f m, p m] := by
  classical
  obtain ⟨b, hb, hbmax⟩ := M.exists_max_image (fun m => s * f m + t * p m) hM
  obtain ⟨m, hm, hmmax⟩ := (M.filter fun m => s * f m + t * p m = s * f b + t * p b).exists_max_image f
    ⟨b, mem_filter.2 ⟨hb, rfl⟩⟩
  rw [mem_filter] at hm
  refine ⟨m, hm.1, fun n hn => (hbmax n hn).trans hm.2.ge, fun n hn hS => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := (band_sup_iff hs ht (h m hm.1) (h n hn)).1 hS
  have e : s * f n + t * p n = s * f b + t * p b := le_antisymm (hbmax n hn) (hm.2 ▸ h2)
  have h4 := hmmax n (mem_filter.2 ⟨hn, e⟩)
  rcases h3 with h3 | h3
  · exact absurd h4 (not_le.2 h3)
  · rw [e, hm.2] at h3; exact lt_irrefl _ h3

end Band

theorem capped_weak {m : ℝ} (hw : ∀ i ∈ P, 0 ≤ w i) (hl : ∀ i ∈ P, x i < y i → m ≤ x i)
    (hm : ∑ i ∈ P, w i * max (y i - x i) 0 ≤ ∑ i ∈ P, w i * max (min (x i) m - min (y i) m) 0) : Weak P w x y := by
  refine weak_iff_caps.2 fun k => ?_
  rcases le_total k m with hk | hk
  · refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
    rcases le_or_gt (y i) (x i) with h | h
    · exact min_le_min_right k h
    · rw [min_eq_right (hk.trans (hl i hi h))]; exact min_le_right _ _
  · have key : ∑ i ∈ P, w i * (max (min (x i) m - min (y i) m) 0 - max (y i - x i) 0) ≤
        ∑ i ∈ P, w i * (min (x i) k - min (y i) k) := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
      rcases le_or_gt (y i) (x i) with h | h
      · rw [max_eq_right (sub_nonpos.2 h), sub_zero, max_eq_left (sub_nonneg.2 (min_le_min_right m h))]
        rcases le_total (x i) m with h1 | h1
        · rw [min_eq_left h1, min_eq_left (h.trans h1), min_eq_left (h1.trans hk), min_eq_left (h.trans (h1.trans hk))]
        · rw [min_eq_right h1]
          rcases le_total (y i) m with h2 | h2
          · rw [min_eq_left h2, min_eq_left (h2.trans hk)]
            linarith [le_min h1 hk]
          · rw [min_eq_right h2, sub_self]; exact sub_nonneg.2 (min_le_min_right k h)
      · have h1 := hl i hi h
        rw [max_eq_left (sub_nonneg.2 h.le), min_eq_right h1, min_eq_right (h1.trans h.le), sub_self, max_self]
        rcases le_total (x i) k with h2 | h2
        · rw [min_eq_left h2]; linarith [min_le_left (y i) k]
        · rw [min_eq_right h2, min_eq_right (h2.trans h.le)]; linarith
    simp only [mul_sub, Finset.sum_sub_distrib] at key
    linarith

theorem capped_sup {m : ℝ} (hw : ∀ i ∈ P, 0 ≤ w i) (hl : ∀ i ∈ P, x i < y i → m ≤ x i)
    (hm : ∑ i ∈ P, w i * max (y i - x i) 0 ≤ ∑ i ∈ P, w i * max (min (x i) m - min (y i) m) 0)
    (hne : ∃ i ∈ P, 0 < w i ∧ x i ≠ y i) : Sup P w x y := by
  obtain ⟨j, hj, hwj, hjne⟩ := hne
  by_cases h0 : ∀ i ∈ P, 0 < w i → y i ≤ x i
  ·
    refine ⟨capped_weak hw hl hm, id, chooser_id, Finset.sum_lt_sum (fun i hi => ?_)
      ⟨j, hj, mul_lt_mul_of_pos_left (lt_of_le_of_ne (h0 j hj hwj) (Ne.symm hjne)) hwj⟩⟩
    rcases (hw i hi).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h0 i hi h) h.le
  · push Not at h0
    obtain ⟨i, hi, hwi, hlt⟩ := h0
    refine ⟨capped_weak hw hl hm, fun z => min z m, chooser_min m, ?_⟩
    have hpos : 0 < ∑ i ∈ P, w i * max (y i - x i) 0 :=
      Finset.sum_pos' (fun a ha => mul_nonneg (hw a ha) (le_max_right _ _))
        ⟨i, hi, mul_pos hwi (lt_max_of_lt_left (sub_pos.2 hlt))⟩
    have e : ∑ i ∈ P, w i * max (min (x i) m - min (y i) m) 0 = ∑ i ∈ P, w i * (min (x i) m - min (y i) m) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rcases le_or_gt (y a) (x a) with h | h
      · rw [max_eq_left (sub_nonneg.2 (min_le_min_right m h))]
      · have h1 := hl a ha h
        rw [min_eq_right h1, min_eq_right (h1.trans h.le), sub_self, max_self]
    rw [e] at hm
    simp only [mul_sub, Finset.sum_sub_distrib] at hm hpos
    linarith

section InContract

variable {W : World} {C : Contract W} {a b : C.Law}

theorem prefers_of_exchange (h : OnLots C (C.welfare a) (C.welfare b) P w x y) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hx : ∀ i ∈ P, ∀ j ∈ P, y i < x i → x j < y j → y i ≤ x j ∧ x i ≤ y j)
    (hm : ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i) : C.Prefers a b :=
  (prefersP_iff h).2 (exchange_weak hw hx hm)

theorem superior_of_exchange (h : OnLots C (C.welfare a) (C.welfare b) P w x y) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hx : ∀ i ∈ P, ∀ j ∈ P, y i < x i → x j < y j → y i ≤ x j ∧ x i ≤ y j)
    (hm : ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i)
    (hs : ∑ i ∈ P, w i * y i < ∑ i ∈ P, w i * x i ∨
      ∃ i ∈ P, 0 < w i ∧ y i < x i ∧ ∀ j ∈ P, x j < y j → y i < x j) :
    C.Superior a b ∧ (a ∈ C.feasible → ¬ C.Justified b) :=
  have hS := (superior_iff h).2 (exchange_sup hw hx hm hs)
  ⟨hS, fun ha => not_justified_of_superior ha hS⟩

theorem not_justified_of_capped {m : ℝ} (h : OnLots C (C.welfare a) (C.welfare b) P w x y) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hl : ∀ i ∈ P, x i < y i → m ≤ x i)
    (hm : ∑ i ∈ P, w i * max (y i - x i) 0 ≤ ∑ i ∈ P, w i * max (min (x i) m - min (y i) m) 0)
    (hne : ∃ i ∈ P, 0 < w i ∧ x i ≠ y i) (ha : a ∈ C.feasible) : ¬ C.Justified b :=
  not_justified_of_superior ha ((superior_iff h).2 (capped_sup hw hl hm hne))

end InContract

section Numbers

example : Sup Finset.univ ![1, 1, 1] ![10, 9, 10] ![6, 11, 12] := by
  refine exchange_sup (fun i _ => by fin_cases i <;> norm_num) ?_ (by norm_num [Fin.sum_univ_three])
    (Or.inr ⟨0, mem_univ _, by norm_num, by norm_num, ?_⟩)
  · intro i _ j _
    fin_cases i <;> fin_cases j <;> norm_num
  · intro j _
    fin_cases j <;> norm_num

theorem exchange_needs_ends : ¬ Weak Finset.univ ![1, 2] ![10, 11 / 2] ![5, 8] := fun h => by
  have := weak_iff_caps.1 h 8
  norm_num [Fin.sum_univ_two] at this

example : Sup (insertNone (Finset.univ : Finset (Fin 2))) (fun o => o.elim (1 * (1 / 2)) ![1, 1])
    (fun o => o.elim 5 fun j => ![5, 9] j - ![1, 2] j) (fun o => o.elim (5 - 8) ![5, 9]) :=
  spare_sup (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j _ => by fin_cases j <;> norm_num)
    (fun j _ => by fin_cases j <;> norm_num) (fun j _ => by fin_cases j <;> norm_num)
    (by norm_num [Fin.sum_univ_two]) (Or.inl (by norm_num))

example : Sup Finset.univ ![1, 1] ![1 / 2, 14 / 5] ![1 / 2, 27 / 10] :=
  (band_sup_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : ¬ Sup Finset.univ ![1, 1] ![(0 : ℝ), 4] ![1, 2] ∧ ¬ Sup Finset.univ ![1, 1] ![(1 : ℝ), 2] ![0, 4] := by
  rw [band_sup_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    band_sup_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : Sup Finset.univ ![1, 1, 1] ![5, 20, 5] ![0, 9, 8] := by
  refine capped_sup (m := 5) (fun i _ => by fin_cases i <;> norm_num) ?_ ?_ ⟨0, mem_univ _, by norm_num, by norm_num⟩
  · intro i _
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]

open SmallTable in

theorem table_onLots (tab : Bool → Fin 3 → Fin 5 → ℝ) (a b : Bool) :
    OnLots (mk tab) ((mk tab).welfare a) ((mk tab).welfare b) (Finset.univ : Finset (Fin 3 × Fin 5)) (fun _ => 1)
      (fun i => tab a i.1 i.2) (fun i => tab b i.1 i.2) := by
  refine ⟨fun _ => 1, fun _ _ => 0, Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ?_⟩⟩
  simp only [one_mul, add_zero, Fintype.sum_prod_type]
  exact ⟨value_eq T φ a, value_eq T φ b⟩

def tab (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := (if l then ![5, 20, 5, 9, 9] else ![0, 9, 8, 9, 9]) b

example : ¬ (SmallTable.mk tab).Justified false := by
  have h := table_onLots tab true false
  refine not_justified_of_capped (C := SmallTable.mk tab) (m := 5) h (fun _ _ => zero_le_one) ?_ ?_
    ⟨((0 : Fin 3), (0 : Fin 5)), mem_univ _, one_pos, by norm_num [tab]⟩ trivial
  · rintro ⟨s, b⟩ -
    fin_cases b <;> norm_num [tab]
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_three]
    norm_num [tab]

def tabFund (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := (if l then ![10, 9, 10, 9, 9] else ![6, 11, 12, 9, 9]) b

example : (SmallTable.mk tabFund).Superior true false ∧ ¬ (SmallTable.mk tabFund).Justified false := by
  have h := table_onLots tabFund true false
  have h := superior_of_exchange (C := SmallTable.mk tabFund) h (fun _ _ => zero_le_one) ?_ ?_
    (Or.inr ⟨((0 : Fin 3), (0 : Fin 5)), mem_univ _, one_pos, by norm_num [tabFund], ?_⟩)
  · exact ⟨h.1, h.2 trivial⟩
  · rintro ⟨s, b⟩ - ⟨s', b'⟩ -
    fin_cases b <;> fin_cases b' <;> norm_num [tabFund]
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_three]
    norm_num [tabFund]
  · rintro ⟨s, b⟩ -
    fin_cases b <;> norm_num [tabFund]

example : ∃ m ∈ (Finset.univ : Finset (Fin 3)),
    (∀ n ∈ Finset.univ, (1 : ℝ) * ![0, 1, 1 / 2] n + 1 * ![4, 2, 14 / 5] n ≤ 1 * ![0, 1, 1 / 2] m + 1 * ![4, 2, 14 / 5] m) ∧
      ∀ n ∈ Finset.univ, ¬ Sup Finset.univ ![(1 : ℝ), 1] ![![0, 1, 1 / 2] n, ![4, 2, 14 / 5] n]
        ![![0, 1, 1 / 2] m, ![4, 2, 14 / 5] m] :=
  band_highest_total (M := (Finset.univ : Finset (Fin 3))) (f := ![0, 1, 1 / 2]) (p := ![4, 2, 14 / 5])
    Finset.univ_nonempty one_pos one_pos fun m _ => by fin_cases m <;> norm_num

end Numbers

end Lex.ExchangeMoves
