import Lex.BareAnyTwo
import Lex.BareExchange
import Lex.ConstFamiliesII

namespace Lex.BareAnySpared

open Finset Contract FiniteLots BareExchange

section Finite

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {a e : ℝ}

noncomputable def paid (P : Finset ι) (w x y : ι → ℝ) : ℝ := ∑ i ∈ P, w i * max (y i - x i) 0

noncomputable def spared (P : Finset ι) (w x y : ι → ℝ) (a : ℝ) : ℝ := ∑ i ∈ P, w i * max (min (x i) a - y i) 0

theorem below {k : ℝ} (hk : k ≤ e) (hpay : ∀ i ∈ P, x i < y i → e ≤ x i) : ∀ i ∈ P, min (y i) k ≤ min (x i) k := fun i hi => by
  rcases lt_or_ge (x i) (y i) with h | h
  · rw [min_eq_right (hk.trans (hpay i hi h))]; exact min_le_right _ _
  · exact min_le_min_right k h

theorem above {k : ℝ} (hk : a ≤ k) (hpay : ∀ i ∈ P, x i < y i → a ≤ y i) (hgain : ∀ i ∈ P, y i < x i → y i ≤ a) :
    ∀ i ∈ P, max (min (x i) a - y i) 0 - max (y i - x i) 0 ≤ min (x i) k - min (y i) k := fun i hi => by
  rcases lt_trichotomy (x i) (y i) with h | h | h
  · have h1 := hpay i hi h
    rw [max_eq_right (by linarith [min_le_right (x i) a]), max_eq_left (by linarith)]
    rcases le_total (y i) k with h2 | h2
    · rw [min_eq_left h2, min_eq_left (h.le.trans h2)]; linarith
    · rw [min_eq_right h2]
      rcases le_total (x i) k with h3 | h3
      · rw [min_eq_left h3]; linarith
      · rw [min_eq_right h3]; linarith
  · rw [h, max_eq_right (by linarith [min_le_left (y i) a]), sub_self, max_self]; linarith
  · have h1 := hgain i hi h
    rw [max_eq_right (by linarith : y i - x i ≤ 0), min_eq_left (h1.trans hk), max_eq_left (by linarith [le_min h.le h1])]
    linarith [min_le_min_left (x i) hk]

theorem between {k : ℝ} (hek : e ≤ k) (hka : k ≤ a) (hpay : ∀ i ∈ P, x i < y i → a ≤ y i ∧ e ≤ x i) (hgain : ∀ i ∈ P, y i < x i → y i ≤ e) :
    ∀ i ∈ P, (k - e) * (max (min (x i) a - y i) 0 - max (y i - x i) 0) ≤ (a - e) * (min (x i) k - min (y i) k) := fun i hi => by
  rcases lt_trichotomy (x i) (y i) with h | h | h
  · obtain ⟨h1, h2⟩ := hpay i hi h
    rw [max_eq_right (by linarith [min_le_right (x i) a]), max_eq_left (by linarith), min_eq_right (hka.trans h1)]
    rcases le_total (x i) k with h3 | h3
    · rw [min_eq_left h3]
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hka), mul_nonneg (sub_nonneg.2 hek) (sub_nonneg.2 h1)]
    · rw [min_eq_right h3]
      nlinarith [mul_nonneg (sub_nonneg.2 hek) (sub_nonneg.2 h.le)]
  · rw [h, max_eq_right (by linarith [min_le_left (y i) a]), sub_self, max_self]; simp
  · have h1 := hgain i hi h
    have h0 : y i ≤ min (x i) a := le_min h.le (h1.trans (hek.trans hka))
    rw [max_eq_right (by linarith : y i - x i ≤ 0), min_eq_left (h1.trans hek), max_eq_left (by linarith)]
    rcases le_total (x i) k with h3 | h3
    · rw [min_eq_left h3, min_eq_left (h3.trans hka)]
      nlinarith [mul_nonneg (sub_nonneg.2 hka) (sub_nonneg.2 h.le)]
    · rw [min_eq_right h3]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hka), mul_nonneg (sub_nonneg.2 hek) (sub_nonneg.2 (min_le_right (x i) a))]

theorem gap_eq (k : ℝ) : ∑ i ∈ P, w i * min (x i) k - ∑ i ∈ P, w i * min (y i) k = ∑ i ∈ P, w i * (min (x i) k - min (y i) k) := by
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

theorem counted_eq : spared P w x y a - paid P w x y = ∑ i ∈ P, w i * (max (min (x i) a - y i) 0 - max (y i - x i) 0) := by
  unfold spared paid
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

theorem weak_of_counted (hw : ∀ i ∈ P, 0 ≤ w i) (hea : e ≤ a) (hpay : ∀ i ∈ P, x i < y i → a ≤ y i ∧ e ≤ x i) (hgain : ∀ i ∈ P, y i < x i → y i ≤ e)
    (h : paid P w x y ≤ spared P w x y a) : Weak P w x y := by
  refine weak_iff_caps.2 fun k => ?_
  have h0 : 0 ≤ ∑ i ∈ P, w i * (max (min (x i) a - y i) 0 - max (y i - x i) 0) := by rw [← counted_eq]; linarith
  rw [← sub_nonneg, gap_eq]
  rcases le_total k e with hk | hk
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sub_nonneg.2 (below hk (fun i hi h => (hpay i hi h).2) i hi))
  rcases le_total a k with hk' | hk'
  · exact h0.trans (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (above hk' (fun i hi h => (hpay i hi h).1) (fun i hi h => (hgain i hi h).trans hea) i hi) (hw i hi))
  rcases hea.eq_or_lt with h1 | h1
  · subst h1; obtain rfl : k = e := le_antisymm hk' hk
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sub_nonneg.2 (below le_rfl (fun i hi h => (hpay i hi h).2) i hi))
  · refine nonneg_of_mul_nonneg_right (a := a - e) ?_ (sub_pos.2 h1)
    refine (mul_nonneg (sub_nonneg.2 hk) h0).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have := mul_le_mul_of_nonneg_left (between hk hk' hpay hgain i hi) (hw i hi)
    calc _ = w i * ((k - e) * (max (min (x i) a - y i) 0 - max (y i - x i) 0)) := by ring
      _ ≤ _ := this
      _ = _ := by ring

theorem sup_of_counted (hw : ∀ i ∈ P, 0 ≤ w i) (hea : e ≤ a) (hpay : ∀ i ∈ P, x i < y i → a ≤ y i ∧ e ≤ x i) (hgain : ∀ i ∈ P, y i < x i → y i ≤ e)
    (h : paid P w x y ≤ spared P w x y a) (hs : paid P w x y < spared P w x y a ∨ ∃ i ∈ P, 0 < w i ∧ y i < x i ∧ y i < e) : Sup P w x y := by
  refine ⟨weak_of_counted hw hea hpay hgain h, ?_⟩
  rcases hs with hs | ⟨i, hi, hwi, h1, h2⟩
  · refine ⟨_, chooser_min a, ?_⟩
    have h0 : 0 < ∑ i ∈ P, w i * (max (min (x i) a - y i) 0 - max (y i - x i) 0) := by rw [← counted_eq]; linarith
    show ∑ i ∈ P, w i * min (y i) a < ∑ i ∈ P, w i * min (x i) a
    rw [← sub_pos, gap_eq]
    exact h0.trans_le (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (above le_rfl (fun i hi h => (hpay i hi h).1) (fun i hi h => (hgain i hi h).trans hea) i hi) (hw i hi))
  · refine ⟨_, chooser_min e, ?_⟩
    have hb := below (k := e) le_rfl (fun i hi h => (hpay i hi h).2)
    exact Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (hb j hj) (hw j hj))
      ⟨i, hi, mul_lt_mul_of_pos_left (by rw [min_eq_left h2.le]; exact lt_min h1 h2) hwi⟩

theorem weak_iff_counted (hw : ∀ i ∈ P, 0 ≤ w i) (hea : e ≤ a) (hpay : ∀ i ∈ P, x i < y i → y i = a ∧ x i = e) (hgain : ∀ i ∈ P, y i < x i → y i ≤ e) :
    Weak P w x y ↔ paid P w x y ≤ spared P w x y a := by
  refine ⟨fun h => ?_, weak_of_counted hw hea (fun i hi h => ⟨(hpay i hi h).1.ge, (hpay i hi h).2.ge⟩) hgain⟩
  have h1 := weak_iff_caps.1 h a
  rw [← sub_nonneg, gap_eq] at h1
  rw [← sub_nonneg, counted_eq]
  refine h1.trans (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi))
  rcases lt_trichotomy (x i) (y i) with h | h | h
  · obtain ⟨h1, h2⟩ := hpay i hi h
    rw [h1, h2, min_eq_left hea, min_self, max_eq_right (sub_nonpos.2 hea), max_eq_left (sub_nonneg.2 hea)]; linarith
  · rw [h, sub_self, sub_self, max_self, sub_zero]; exact le_max_right _ _
  · rw [max_eq_right (by linarith : y i - x i ≤ 0), min_eq_left ((hgain i hi h).trans hea)]; linarith [le_max_left (min (x i) a - y i) 0]

theorem weak_of_light (hw : ∀ i ∈ P, 0 ≤ w i) (hone : ∀ i ∈ P, ∀ j ∈ P, x i < y i → x j < y j → i = j)
    (hlow : ∀ i ∈ P, ∀ j ∈ P, x i < y i → y j < x j → y j ≤ x i ∧ w i ≤ w j) (hm : ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i) : Weak P w x y := by
  classical
  by_cases hp : ∃ p ∈ P, x p < y p
  · obtain ⟨p, hp, hlt⟩ := hp
    refine weak_of_counted hw (e := x p) (a := y p) hlt.le (fun i hi h => by obtain rfl := hone i hi p hp h hlt; exact ⟨le_rfl, le_rfl⟩)
      (fun j hj h => (hlow p hp j hj hlt h).1) ?_
    have hpd : paid P w x y = w p * (y p - x p) := by
      unfold paid
      rw [Finset.sum_eq_single p (fun i hi hne => ?_) (fun h => absurd hp h), max_eq_left (by linarith)]
      rw [max_eq_right (sub_nonpos.2 (not_lt.1 fun h => hne (hone i hi p hp h hlt))), mul_zero]
    have hsn : ∀ i ∈ P, 0 ≤ w i * max (min (x i) (y p) - y i) 0 := fun i hi => mul_nonneg (hw i hi) (le_max_right _ _)
    rw [hpd]
    by_cases hj : ∃ j ∈ P, y j < x j ∧ y p < x j
    · obtain ⟨j, hj, h1, h2⟩ := hj
      obtain ⟨h3, h4⟩ := hlow p hp j hj hlt h1
      refine le_trans ?_ (Finset.single_le_sum hsn hj)
      show _ ≤ w j * max (min (x j) (y p) - y j) 0
      rw [min_eq_right h2.le, max_eq_left (by linarith)]
      exact mul_le_mul h4 (by linarith) (by linarith) (hw j hj)
    · push Not at hj
      have : ∑ i ∈ P, w i * (x i - y i) ≤ spared P w x y (y p) - paid P w x y := by
        rw [counted_eq]
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
        rcases lt_or_ge (y i) (x i) with h | h
        · rw [min_eq_left (hj i hi h), max_eq_right (by linarith : y i - x i ≤ 0)]; linarith [le_max_left (x i - y i) 0]
        · rw [max_eq_left (by linarith : 0 ≤ y i - x i)]; linarith [le_max_right (min (x i) (y p) - y i) 0]
      have e1 : ∑ i ∈ P, w i * (x i - y i) = ∑ i ∈ P, w i * x i - ∑ i ∈ P, w i * y i := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hpd] at this; linarith
  · push Not at hp
    exact fun φ hφ => Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (hp i hi)) (hw i hi)

theorem weak_of_common_end {h : ℝ} (hw : ∀ i ∈ P, 0 ≤ w i) (hpay : ∀ i ∈ P, x i < y i → e ≤ x i) (hgain : ∀ i ∈ P, y i < x i → y i ≤ e ∧ x i = h)
    (hmass : ∑ i ∈ P with x i < y i, w i ≤ ∑ i ∈ P with y i < x i, w i) (hm : ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i) : Weak P w x y := by
  refine weak_iff_caps.2 fun k => ?_
  rw [← sub_nonneg, gap_eq]
  rcases le_total k e with hk | hk
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sub_nonneg.2 (below hk hpay i hi))
  rcases le_total k h with hk' | hk'
  · rw [Finset.sum_filter, Finset.sum_filter] at hmass
    have h1 : 0 ≤ ∑ i ∈ P, (k - e) * ((if y i < x i then w i else 0) - if x i < y i then w i else 0) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]; exact mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hmass)
    refine h1.trans (Finset.sum_le_sum fun i hi => ?_)
    have hwi := hw i hi
    rcases lt_trichotomy (x i) (y i) with h2 | h2 | h2
    · rw [ite_eq_right h2.asymm, ite_eq_left h2]
      have : -(k - e) ≤ min (x i) k - min (y i) k := by linarith [min_le_right (y i) k, le_min (hpay i hi h2) hk]
      nlinarith [mul_le_mul_of_nonneg_left this hwi]
    · rw [h2, ite_eq_right (lt_irrefl _)]; simp
    · obtain ⟨h3, h4⟩ := hgain i hi h2
      rw [ite_eq_left h2, ite_eq_right h2.asymm, h4, min_eq_right hk', min_eq_left (h3.trans hk)]
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : k - e ≤ k - y i) hwi]
  · have h1 : 0 ≤ ∑ i ∈ P, w i * (x i - y i) := by
      have : ∑ i ∈ P, w i * (x i - y i) = ∑ i ∈ P, w i * x i - ∑ i ∈ P, w i * y i := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    refine h1.trans (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi))
    rcases le_or_gt (y i) (x i) with h2 | h2
    · rcases h2.eq_or_lt with h3 | h3
      · rw [h3]; linarith
      · obtain ⟨h4, h5⟩ := hgain i hi h3
        rw [min_eq_left (h4.trans hk), min_eq_left (h5.trans_le hk')]
    · rcases le_total (y i) k with h3 | h3
      · rw [min_eq_left h3, min_eq_left (h2.le.trans h3)]
      · rw [min_eq_right h3]; linarith [le_min h2.le (le_refl (x i)), min_le_left (x i) k, le_min (le_refl (x i)) (le_refl (x i)),
          show x i - y i + k ≤ min (x i) k from le_min (by linarith) (by linarith)]

theorem heavy_payer : (∑ i : Fin 2, ![4, 1] i * ![5, 0] i < ∑ i : Fin 2, ![4, 1] i * (![3, 10] i : ℝ)) ∧
    ¬ Weak (Finset.univ : Finset (Fin 2)) ![4, 1] ![3, 10] ![5, 0] := by
  refine ⟨by norm_num [Fin.sum_univ_two], fun h => ?_⟩
  have := weak_iff_caps.1 h 5
  norm_num [Fin.sum_univ_two] at this

end Finite

variable {W : World} {C : Contract W} {S : Finset W.Being} {l l' : C.Law} {u v : C.State → W.Being → ℝ} {a e : ℝ}

noncomputable def paidIn (C : Contract W) (S : Finset W.Being) (u v : C.State → W.Being → ℝ) : ℝ :=
  paid (posG C S) (wtP C) (fun q => u q.1 q.2) (fun q => v q.1 q.2)

noncomputable def sparedIn (C : Contract W) (S : Finset W.Being) (u v : C.State → W.Being → ℝ) (a : ℝ) : ℝ :=
  spared (posG C S) (wtP C) (fun q => u q.1 q.2) (fun q => v q.1 q.2) a

theorem superior_of_counted (hout : ∀ s b, b ∉ S → C.welfare l s b ≤ C.welfare l' s b) (hea : e ≤ a)
    (hpay : ∀ s, ∀ b ∈ S, C.welfare l' s b < C.welfare l s b → a ≤ C.welfare l s b ∧ e ≤ C.welfare l' s b)
    (hgain : ∀ s, ∀ b ∈ S, C.welfare l s b < C.welfare l' s b → C.welfare l s b ≤ e)
    (h : paidIn C S (C.welfare l') (C.welfare l) ≤ sparedIn C S (C.welfare l') (C.welfare l) a)
    (hs : paidIn C S (C.welfare l') (C.welfare l) < sparedIn C S (C.welfare l') (C.welfare l) a ∨
      ∃ s, ∃ b ∈ S, C.welfare l s b < C.welfare l' s b ∧ C.welfare l s b < e) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hS : C.Superior l' l := superiorP_of_table hout (sup_of_counted (fun i _ => wtP_nonneg i) hea
    (fun i hi => hpay i.1 i.2 (Finset.mem_product.1 hi).2) (fun i hi => hgain i.1 i.2 (Finset.mem_product.1 hi).2) h
    (hs.imp id fun ⟨s, b, hb, h1, h2⟩ => ⟨(s, b), Finset.mem_product.2 ⟨C.mem_states s, hb⟩, C.weight_pos s b, h1, h2⟩))
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem prefers_iff_counted (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b) (hea : e ≤ a)
    (hpay : ∀ s, ∀ b ∈ S, C.welfare l' s b < C.welfare l s b → C.welfare l s b = a ∧ C.welfare l' s b = e)
    (hgain : ∀ s, ∀ b ∈ S, C.welfare l s b < C.welfare l' s b → C.welfare l s b ≤ e) :
    C.Prefers l' l ↔ paidIn C S (C.welfare l') (C.welfare l) ≤ sparedIn C S (C.welfare l') (C.welfare l) a :=
  (prefersP_iff (BareAnyTwo.onLots S ho)).trans (weak_iff_counted (fun i _ => wtP_nonneg i) hea
    (fun i hi => hpay i.1 i.2 (Finset.mem_product.1 hi).2) (fun i hi => hgain i.1 i.2 (Finset.mem_product.1 hi).2))

theorem sum_states (f : W.Being → ℝ → ℝ) (u : C.State → W.Being → ℝ) :
    ∑ q ∈ posG C S, wtP C q * f q.2 (u q.1 q.2) = ∑ s ∈ C.states, C.prob s * ∑ b ∈ S, C.chance b * f b (u s b) := by
  rw [Finset.sum_product]
  exact Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring

theorem superiorP_of_light_payer (hout : ∀ s b, b ∉ S → v s b ≤ u s b) (hone : ∀ s, ∀ b ∈ S, ∀ c ∈ S, u s b < v s b → u s c < v s c → b = c)
    (hlow : ∀ s, ∀ b ∈ S, ∀ c ∈ S, u s b < v s b → v s c < u s c → v s c ≤ u s b ∧ C.chance b ≤ C.chance c)
    (hm : ∀ s, ∑ b ∈ S, C.chance b * v s b ≤ ∑ b ∈ S, C.chance b * u s b)
    (hs : (∃ s, ∑ b ∈ S, C.chance b * v s b < ∑ b ∈ S, C.chance b * u s b) ∨
      ∃ s, ∃ c ∈ S, v s c < u s c ∧ ∀ b ∈ S, u s b < v s b → v s c < u s b) : SuperiorP C u v := by
  have key : ∀ s, Weak S C.chance (u s) (v s) := fun s =>
    weak_of_light (fun b _ => (C.chance_pos b).le) (hone s) (hlow s) (hm s)
  have hall : ∀ φ, Chooser φ → ∀ s ∈ C.states, C.prob s * ∑ b ∈ S, C.chance b * φ (v s b) ≤ C.prob s * ∑ b ∈ S, C.chance b * φ (u s b) :=
    fun φ hφ s _ => mul_le_mul_of_nonneg_left (key s φ hφ) (C.prob_pos s).le
  refine superiorP_of_table hout ⟨fun φ hφ => ?_, ?_⟩
  · rw [sum_states (fun _ => φ) u, sum_states (fun _ => φ) v]; exact Finset.sum_le_sum (hall φ hφ)
  · rcases hs with ⟨s, h⟩ | ⟨s, c, hc, h1, h2⟩
    · refine ⟨id, chooser_id, ?_⟩
      rw [sum_states (fun _ => id) u, sum_states (fun _ => id) v]
      exact Finset.sum_lt_sum (hall id chooser_id) ⟨s, C.mem_states s, mul_lt_mul_of_pos_left h (C.prob_pos s)⟩
    · obtain ⟨k, hk1, hk2⟩ : ∃ k, v s c < k ∧ ∀ b ∈ S, u s b < v s b → k ≤ u s b := by
        by_cases hp : ∃ p ∈ S, u s p < v s p
        · obtain ⟨p, hp, hlt⟩ := hp
          exact ⟨u s p, h2 p hp hlt, fun b hb h => by rw [hone s b hb p hp h hlt]⟩
        · push Not at hp
          exact ⟨u s c, h1, fun b hb h => absurd h (not_lt.2 (hp b hb))⟩
      refine ⟨_, chooser_min k, ?_⟩
      rw [sum_states (fun _ t => min t k) u, sum_states (fun _ t => min t k) v]
      refine Finset.sum_lt_sum (hall _ (chooser_min k)) ⟨s, C.mem_states s, mul_lt_mul_of_pos_left ?_ (C.prob_pos s)⟩
      exact Finset.sum_lt_sum (fun b hb => mul_le_mul_of_nonneg_left (below (P := S) le_rfl hk2 b hb) (C.chance_pos b).le)
        ⟨c, hc, mul_lt_mul_of_pos_left (by rw [min_eq_left hk1.le]; exact lt_min h1 hk1) (C.chance_pos c)⟩

theorem superior_of_light_payer (hout : ∀ s b, b ∉ S → C.welfare l s b ≤ C.welfare l' s b)
    (hone : ∀ s, ∀ b ∈ S, ∀ c ∈ S, C.welfare l' s b < C.welfare l s b → C.welfare l' s c < C.welfare l s c → b = c)
    (hlow : ∀ s, ∀ b ∈ S, ∀ c ∈ S, C.welfare l' s b < C.welfare l s b → C.welfare l s c < C.welfare l' s c →
      C.welfare l s c ≤ C.welfare l' s b ∧ C.chance b ≤ C.chance c)
    (hm : ∀ s, ∑ b ∈ S, C.chance b * C.welfare l s b ≤ ∑ b ∈ S, C.chance b * C.welfare l' s b)
    (hs : (∃ s, ∑ b ∈ S, C.chance b * C.welfare l s b < ∑ b ∈ S, C.chance b * C.welfare l' s b) ∨
      ∃ s, ∃ c ∈ S, C.welfare l s c < C.welfare l' s c ∧ ∀ b ∈ S, C.welfare l' s b < C.welfare l s b → C.welfare l s c < C.welfare l' s b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  have hS : C.Superior l' l := superiorP_of_light_payer hout hone hlow hm hs
  ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem superiorAPG_of_light_payer {cap : W.Being → Prop} (hout : ∀ s b, b ∉ S → C.apgProfile cap (C.welfare l) s b ≤ C.apgProfile cap (C.welfare l') s b)
    (hone : ∀ s, ∀ b ∈ S, ∀ c ∈ S, C.apgProfile cap (C.welfare l') s b < C.apgProfile cap (C.welfare l) s b →
      C.apgProfile cap (C.welfare l') s c < C.apgProfile cap (C.welfare l) s c → b = c)
    (hlow : ∀ s, ∀ b ∈ S, ∀ c ∈ S, C.apgProfile cap (C.welfare l') s b < C.apgProfile cap (C.welfare l) s b →
      C.apgProfile cap (C.welfare l) s c < C.apgProfile cap (C.welfare l') s c →
      C.apgProfile cap (C.welfare l) s c ≤ C.apgProfile cap (C.welfare l') s b ∧ C.chance b ≤ C.chance c)
    (hm : ∀ s, ∑ b ∈ S, C.chance b * C.apgProfile cap (C.welfare l) s b ≤ ∑ b ∈ S, C.chance b * C.apgProfile cap (C.welfare l') s b)
    (hs : (∃ s, ∑ b ∈ S, C.chance b * C.apgProfile cap (C.welfare l) s b < ∑ b ∈ S, C.chance b * C.apgProfile cap (C.welfare l') s b) ∨
      ∃ s, ∃ c ∈ S, C.apgProfile cap (C.welfare l) s c < C.apgProfile cap (C.welfare l') s c ∧
        ∀ b ∈ S, C.apgProfile cap (C.welfare l') s b < C.apgProfile cap (C.welfare l) s b → C.apgProfile cap (C.welfare l) s c < C.apgProfile cap (C.welfare l') s b) :
    C.SuperiorAPG cap l' l := superiorP_of_light_payer hout hone hlow hm hs

open Classical in

theorem superior_of_common_end {h : ℝ} (hout : ∀ s b, b ∉ S → C.welfare l s b ≤ C.welfare l' s b)
    (hpay : ∀ s, ∀ b ∈ S, C.welfare l' s b < C.welfare l s b → e ≤ C.welfare l' s b)
    (hgain : ∀ s, ∀ b ∈ S, C.welfare l s b < C.welfare l' s b → C.welfare l s b ≤ e ∧ C.welfare l' s b = h)
    (hmass : ∑ q ∈ posG C S with C.welfare l' q.1 q.2 < C.welfare l q.1 q.2, wtP C q ≤ ∑ q ∈ posG C S with C.welfare l q.1 q.2 < C.welfare l' q.1 q.2, wtP C q)
    (hm : ∑ q ∈ posG C S, wtP C q * C.welfare l q.1 q.2 < ∑ q ∈ posG C S, wtP C q * C.welfare l' q.1 q.2) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hS : C.Superior l' l := superiorP_of_table hout ⟨weak_of_common_end (e := e) (h := h) (fun i _ => wtP_nonneg i)
    (fun i hi => hpay i.1 i.2 (Finset.mem_product.1 hi).2) (fun i hi => hgain i.1 i.2 (Finset.mem_product.1 hi).2) (by convert hmass) hm.le, id, chooser_id, hm⟩
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem two_creditors_iff {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y) (ho : ∀ s b, b ≠ x → b ≠ y → C.welfare l' s b = C.welfare l s b)
    {T m : ℝ} {lo : C.State → ℝ} (hm : m ≤ T / 2) (hlo : ∀ s, lo s ≤ T / 2) (hx : ∀ s, C.welfare l' s x = m) (hy : ∀ s, C.welfare l' s y = T - m)
    (hr : ∀ s, (C.welfare l s x = lo s ∧ C.welfare l s y = T - lo s) ∨ (C.welfare l s x = T - lo s ∧ C.welfare l s y = lo s)) :
    C.Prefers l' l ↔ ∑ s ∈ C.states, C.prob s * lo s ≤ ∑ s ∈ C.states, C.prob s * m := by
  classical
  have h1 : ∀ k : ℝ, ∑ i ∈ C.states ×ˢ ({x, y} : Finset W.Being), C.prob i.1 * C.chance i.2 * min (C.welfare l i.1 i.2) k =
      C.chance x * ∑ s ∈ C.states, C.prob s * (min (lo s) k + min (T - lo s) k) := fun k => by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_pair hxy, ← hch]
    rcases hr s with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> ring
  have h2 : ∀ k : ℝ, ∑ i ∈ C.states ×ˢ ({x, y} : Finset W.Being), C.prob i.1 * C.chance i.2 * min (C.welfare l' i.1 i.2) k =
      C.chance x * ∑ s ∈ C.states, C.prob s * (min m k + min (T - m) k) := fun k => by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_pair hxy, ← hch, hx, hy]; ring
  rw [BareAnyTwo.prefers_iff_caps (S := {x, y}) fun s b hb => ho s b (fun h => hb (by simp [h])) (fun h => hb (by simp [h]))]
  have hx0 := C.chance_pos x
  constructor
  · intro h
    have := h (T / 2)
    rw [h1, h2] at this
    have h3 := le_of_mul_le_mul_left this hx0
    rw [min_eq_left hm, min_eq_right (by linarith : T / 2 ≤ T - m), Finset.sum_congr rfl fun s _ => by
      rw [min_eq_left (hlo s), min_eq_right (by linarith [hlo s] : T / 2 ≤ T - lo s)]] at h3
    simp only [mul_add, Finset.sum_add_distrib] at h3
    linarith
  · intro h k
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left ?_ hx0.le

    obtain ⟨g, hg0, hg⟩ : ∃ g : ℝ, 0 ≤ g ∧ ∀ z, z ≤ T / 2 → min z k + min (T - z) k ≤ min m k + min (T - m) k + g * (z - m) := by
      rcases le_total k m with hk | hk
      · refine ⟨0, le_rfl, fun z _ => ?_⟩
        rw [min_eq_right hk, min_eq_right (by linarith : k ≤ T - m)]
        linarith [min_le_right z k, min_le_right (T - z) k]
      · refine ⟨if k ≤ T - m then 1 else 0, by split_ifs <;> norm_num, fun z hz => ?_⟩
        rw [min_eq_left hk]
        split_ifs with h3
        · rw [min_eq_right h3]; linarith [min_le_left z k, min_le_right (T - z) k]
        · rw [min_eq_left (not_le.1 h3).le]; linarith [min_le_left z k, min_le_left (T - z) k]
    calc ∑ s ∈ C.states, C.prob s * (min (lo s) k + min (T - lo s) k)
        ≤ ∑ s ∈ C.states, C.prob s * (min m k + min (T - m) k + g * (lo s - m)) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hg _ (hlo s)) (C.prob_pos s).le
      _ = ∑ s ∈ C.states, C.prob s * (min m k + min (T - m) k) + g * (∑ s ∈ C.states, C.prob s * lo s - ∑ s ∈ C.states, C.prob s * m) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ ≤ _ := by linarith [mul_nonneg hg0 (sub_nonneg.2 h)]

theorem budget_per_head [Nonempty C.State] [DecidableEq W.Being] {P L : Finset W.Being} (hdisj : Disjoint P L) (hP : P.Nonempty) (hL : L.Nonempty) {w0 x R : ℝ} {y : C.State → W.Being → ℝ}
    (hR : 0 < R) (hch : ∀ b ∈ P ∪ L, C.chance b = w0) (hy : ∀ s, ∀ b ∈ L, y s b ≤ x) (hp : ∀ s, ∀ b ∈ P, C.welfare l s b = x + R / #P) (hl : ∀ s, ∀ b ∈ L, C.welfare l s b = y s b)
    (hp' : ∀ s, ∀ b ∈ P, C.welfare l' s b = x + R / #(P ∪ L)) (hl' : ∀ s, ∀ b ∈ L, C.welfare l' s b = y s b + R / #(P ∪ L))
    (hout : ∀ s b, b ∉ P ∪ L → C.welfare l s b ≤ C.welfare l' s b) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hcP : (0 : ℝ) < #P := by exact_mod_cast hP.card_pos
  have hcL : (0 : ℝ) < #L := by exact_mod_cast hL.card_pos
  have hcN : (#(P ∪ L) : ℝ) = #P + #L := by rw [Finset.card_union_of_disjoint hdisj]; push_cast; ring
  have hN : (0 : ℝ) < #(P ∪ L) := by rw [hcN]; linarith
  have h1 : 0 < R / #(P ∪ L) := div_pos hR hN
  have h2 : R / #(P ∪ L) < R / #P := div_lt_div_of_pos_left hR hcP (by rw [hcN]; linarith)
  refine superior_of_counted (e := x + R / #(P ∪ L)) (a := x + R / #P) hout (by linarith) (fun s b hb h => ?_) (fun s b hb h => ?_) (le_of_eq ?_) (Or.inr ?_)
  · rcases Finset.mem_union.1 hb with hb | hb
    · rw [hp s b hb, hp' s b hb]; exact ⟨le_rfl, le_rfl⟩
    · rw [hl s b hb, hl' s b hb] at h; linarith
  · rcases Finset.mem_union.1 hb with hb | hb
    · rw [hp s b hb, hp' s b hb] at h; linarith
    · rw [hl s b hb]; linarith [hy s b hb]
  · have eP : paidIn C (P ∪ L) (C.welfare l') (C.welfare l) = ∑ s ∈ C.states, C.prob s * (w0 * (#P * (R / #P - R / #(P ∪ L)))) := by
      unfold paidIn paid
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_union hdisj, Finset.sum_congr rfl fun b hb => by
          rw [show wtP C (s, b) = C.prob s * w0 from by rw [← hch b (Finset.mem_union_left _ hb)]], Finset.sum_eq_zero (s := L) fun b hb => by
          show wtP C (s, b) * max (C.welfare l s b - C.welfare l' s b) 0 = 0
          rw [hl s b hb, hl' s b hb, max_eq_right (by linarith), mul_zero], add_zero,
        Finset.sum_congr rfl fun b hb => by
          show C.prob s * w0 * max (C.welfare l s b - C.welfare l' s b) 0 = C.prob s * w0 * (R / #P - R / #(P ∪ L))
          rw [hp s b hb, hp' s b hb, max_eq_left (by linarith)]; ring, Finset.sum_const, nsmul_eq_mul]
      ring
    have eL : sparedIn C (P ∪ L) (C.welfare l') (C.welfare l) (x + R / #P) = ∑ s ∈ C.states, C.prob s * (w0 * (#L * (R / #(P ∪ L)))) := by
      unfold sparedIn spared
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_union hdisj, Finset.sum_eq_zero (s := P) fun b hb => by
          show wtP C (s, b) * max (min (C.welfare l' s b) (x + R / #P) - C.welfare l s b) 0 = 0
          rw [hp s b hb, max_eq_right (by linarith [min_le_right (C.welfare l' s b) (x + R / #P)]), mul_zero], zero_add,
        Finset.sum_congr rfl fun b hb => by
          show wtP C (s, b) * max (min (C.welfare l' s b) (x + R / #P) - C.welfare l s b) 0 = C.prob s * w0 * (R / #(P ∪ L))
          rw [hl s b hb, hl' s b hb, min_eq_left (by linarith [hy s b hb]), max_eq_left (by linarith),
            show wtP C (s, b) = C.prob s * w0 from by rw [← hch b (Finset.mem_union_right _ hb)]]; ring, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [eP, eL, hcN]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h3 : (#P : ℝ) + #L ≠ 0 := by linarith
    field_simp
    ring
  · obtain ⟨s⟩ := ‹Nonempty C.State›
    obtain ⟨b, hb⟩ := hL
    refine ⟨s, b, Finset.mem_union_right _ hb, ?_, ?_⟩
    · rw [hl s b hb, hl' s b hb]; linarith
    · rw [hl s b hb]; linarith [hy s b hb]

theorem sure_cost_iff {w r q c H : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hcH : c ≤ H) :
    (∀ φ, Chooser φ → q * φ (w - H) + (1 - q) * φ w ≤ r * φ (w - c) + (1 - r) * φ w) ↔ r * c ≤ q * H :=
  ⟨fun h => by have := h id chooser_id; simp only [id] at this; linarith, fun h _ hφ => ConstFamiliesII.twoPoint_prefers hφ hr hc hcH h⟩

open Lex.SmallTable (mk)

noncomputable def wS : Bool → Fin 3 → Fin 5 → ℝ := fun l _ b =>
  if b = 0 then (if l then 3 else 5) else if b = 1 then (if l then 4 else 0) else if b = 2 then (if l then 4 else 1) else 6

theorem numbers_spared : (mk wS).Superior true false ∧ ¬ (mk wS).Justified false ∧ wS true 0 0 < wS false 0 0 := by
  have r := superior_of_light_payer (C := mk wS) (S := ({0, 1, 2} : Finset (Fin 5))) (l := false) (l' := true)
    (fun s b hb => by
      show wS false s b ≤ wS true s b
      fin_cases b <;> first | (exact absurd (by decide) hb) | norm_num [wS])
    (fun s b hb c hc h1 h2 => by
      change wS true s b < wS false s b at h1
      change wS true s c < wS false s c at h2
      fin_cases hb <;> fin_cases hc <;> first | rfl | (exfalso; norm_num [wS] at h1; done) | (exfalso; norm_num [wS] at h2))
    (fun s b hb c hc h1 h2 => by
      change wS true s b < wS false s b at h1
      change wS false s c < wS true s c at h2
      refine ⟨?_, le_rfl⟩
      show wS false s c ≤ wS true s b
      fin_cases hb <;> fin_cases hc <;> first | (exfalso; norm_num [wS] at h1; done) | (exfalso; norm_num [wS] at h2; done) | norm_num [wS])
    (fun s => by
      show ∑ b ∈ ({0, 1, 2} : Finset (Fin 5)), (1 : ℝ) * wS false s b ≤ ∑ b ∈ ({0, 1, 2} : Finset (Fin 5)), (1 : ℝ) * wS true s b
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      norm_num [wS])
    (Or.inl ⟨(0 : Fin 3), by
      show ∑ b ∈ ({0, 1, 2} : Finset (Fin 5)), (1 : ℝ) * wS false 0 b < ∑ b ∈ ({0, 1, 2} : Finset (Fin 5)), (1 : ℝ) * wS true 0 b
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      norm_num [wS]⟩)
  exact ⟨r.1, r.2 (Set.mem_univ _), by norm_num [wS]⟩

theorem sum_pos3 (w : Bool → Fin 3 → Fin 5 → ℝ) (f : Fin 3 × Fin 5 → ℝ) : ∑ i ∈ posG (mk w) ({0, 1, 2} : Finset (Fin 5)), f i = ∑ s : Fin 3, (f (s, 0) + (f (s, 1) + f (s, 2))) := by
  rw [Finset.sum_product]
  exact Finset.sum_congr rfl fun s _ => by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]

theorem numbers_common_end : (mk wS).Superior true false ∧ ¬ (mk wS).Justified false := by
  classical
  have r := superior_of_common_end (C := mk wS) (S := ({0, 1, 2} : Finset (Fin 5))) (l := false) (l' := true) (e := 3) (h := 4)
    (fun s b hb => by
      show wS false s b ≤ wS true s b
      fin_cases b <;> first | (exact absurd (by decide) hb) | norm_num [wS])
    (fun s b hb h1 => by
      change wS true s b < wS false s b at h1
      show (3 : ℝ) ≤ wS true s b
      fin_cases hb <;> first | (exfalso; norm_num [wS] at h1; done) | norm_num [wS])
    (fun s b hb h1 => by
      change wS false s b < wS true s b at h1
      show wS false s b ≤ 3 ∧ wS true s b = 4
      fin_cases hb <;> first | (exfalso; norm_num [wS] at h1; done) | norm_num [wS])
    (by
      rw [Finset.sum_filter, Finset.sum_filter, sum_pos3, sum_pos3]
      refine Finset.sum_le_sum fun s _ => ?_
      show ((if wS true s 0 < wS false s 0 then (1 : ℝ) * 1 else 0) + ((if wS true s 1 < wS false s 1 then (1 : ℝ) * 1 else 0) + if wS true s 2 < wS false s 2 then (1 : ℝ) * 1 else 0)) ≤
        (if wS false s 0 < wS true s 0 then (1 : ℝ) * 1 else 0) + ((if wS false s 1 < wS true s 1 then (1 : ℝ) * 1 else 0) + if wS false s 2 < wS true s 2 then (1 : ℝ) * 1 else 0)
      norm_num [wS])
    (by
      rw [sum_pos3, sum_pos3]
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => ?_
      show (1 : ℝ) * 1 * wS false s 0 + (1 * 1 * wS false s 1 + 1 * 1 * wS false s 2) < 1 * 1 * wS true s 0 + (1 * 1 * wS true s 1 + 1 * 1 * wS true s 2)
      norm_num [wS])
  exact ⟨r.1, r.2 (Set.mem_univ _)⟩

noncomputable def wB : Bool → Fin 3 → Fin 5 → ℝ := fun l _ b => if b = 0 then (if l then 7 else 9) else if b = 1 then (if l then 3 else 1) else 6

theorem numbers_budget : ((mk wB).Superior true false ∧ ¬ (mk wB).Justified false) ∧ (mk wB).Prefers true false := by
  constructor
  · have r := budget_per_head (C := mk wB) (l := false) (l' := true) (P := ({0} : Finset (Fin 5))) (L := ({1} : Finset (Fin 5))) (w0 := 1) (x := 5) (R := 4) (y := fun _ _ => 1)
      (by decide) (by decide) (by decide) (by norm_num) (fun _ _ => rfl) (fun _ _ _ => by norm_num)
      (fun s b hb => by obtain rfl := Finset.mem_singleton.1 hb; show wB false s 0 = _; norm_num [wB])
      (fun s b hb => by obtain rfl := Finset.mem_singleton.1 hb; show wB false s 1 = _; norm_num [wB])
      (fun s b hb => by
        obtain rfl := Finset.mem_singleton.1 hb
        show wB true s 0 = 5 + 4 / ((#(({0} : Finset (Fin 5)) ∪ {1}) : ℕ) : ℝ)
        rw [show #(({0} : Finset (Fin 5)) ∪ {1}) = 2 from by decide]; norm_num [wB])
      (fun s b hb => by
        obtain rfl := Finset.mem_singleton.1 hb
        show wB true s 1 = 1 + 4 / ((#(({0} : Finset (Fin 5)) ∪ {1}) : ℕ) : ℝ)
        rw [show #(({0} : Finset (Fin 5)) ∪ {1}) = 2 from by decide]; norm_num [wB])
      (fun s b hb => by
        show wB false s b ≤ wB true s b
        fin_cases b <;> first | (exact absurd (by decide) hb) | norm_num [wB])
    exact ⟨r.1, r.2 (Set.mem_univ _)⟩
  · refine (two_creditors_iff (C := mk wB) (l := false) (l' := true) (x := (1 : Fin 5)) (y := (0 : Fin 5)) (T := 10) (m := 3) (lo := fun _ => 1) (by decide) rfl
      (fun s b h1 h0 => ?_) (by norm_num) (fun _ => by norm_num) (fun s => ?_) (fun s => ?_) (fun s => Or.inl ⟨?_, ?_⟩)).2
      (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by norm_num) ((mk wB).prob_pos s).le)
    · show wB true s b = wB false s b
      simp [wB, h0, h1]
    · show wB true s 1 = 3; norm_num [wB]
    · show wB true s 0 = 10 - 3; norm_num [wB]
    · show wB false s 1 = 1; norm_num [wB]
    · show wB false s 0 = 10 - 1; norm_num [wB]

end Lex.BareAnySpared
