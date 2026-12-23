import Lex.AveragedConvictions
import Lex.NYDLimitsBurden
import Lex.AmountDue

namespace Lex.HearingBurden

open Finset Contract FiniteLots
open Lex.LevelRange (lev)

section Hearing

variable {ι : Type*} {I J : Finset ι} [DecidableEq ι] {w x y : ι → ℝ} {m : ℝ}

structure Hearing (I J : Finset ι) (w x y : ι → ℝ) (m : ℝ) : Prop where
  disj : Disjoint I J
  pos : ∀ i ∈ I ∪ J, 0 ≤ w i

  low : ∀ i ∈ I, x i ≤ m ∧ y i ≤ m

  pay : ∀ j ∈ J, m ≤ x j ∧ x j ≤ y j

  worth : ∑ i ∈ I ∪ J, w i * y i ≤ ∑ i ∈ I ∪ J, w i * x i

noncomputable def shortfall (I : Finset ι) (w x : ι → ℝ) (k : ℝ) : ℝ := ∑ i ∈ I, w i * max (k - x i) 0

omit [DecidableEq ι] in
theorem caps_eq (P : Finset ι) (w x : ι → ℝ) (k : ℝ) : ∑ i ∈ P, w i * min (x i) k = (∑ i ∈ P, w i) * k - shortfall P w x k := by
  unfold shortfall
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (x i) k with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

theorem hearing_iff (H : Hearing I J w x y m) :
    Weak (I ∪ J) w x y ↔ ∀ k, shortfall I w x k ≤ shortfall I w y k := by
  have hI : ∀ i ∈ I, 0 ≤ w i := fun i hi => H.pos i (mem_union_left _ hi)
  have hJ : ∀ i ∈ J, 0 ≤ w i := fun i hi => H.pos i (mem_union_right _ hi)
  have hw := H.worth
  rw [sum_union H.disj, sum_union H.disj] at hw
  have hJle : ∑ j ∈ J, w j * x j ≤ ∑ j ∈ J, w j * y j :=
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (H.pay j hj).2 (hJ j hj)

  have hhigh : ∀ k, m ≤ k → shortfall I w x k ≤ shortfall I w y k := fun k hk => by
    have e : ∀ z : ι → ℝ, (∀ i ∈ I, z i ≤ m) → shortfall I w z k = (∑ i ∈ I, w i) * k - ∑ i ∈ I, w i * z i := fun z hz => by
      unfold shortfall
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun i hi => by rw [max_eq_left (by linarith [hz i hi])]; ring
    rw [e x fun i hi => (H.low i hi).1, e y fun i hi => (H.low i hi).2]
    linarith
  rw [weak_iff_caps]
  constructor
  · intro h k
    rcases le_total m k with hk | hk
    · exact hhigh k hk
    · have h1 := h k
      rw [sum_union H.disj, sum_union H.disj, caps_eq I, caps_eq I] at h1
      have h2 : ∑ i ∈ J, w i * min (y i) k = ∑ i ∈ J, w i * min (x i) k := sum_congr rfl fun j hj => by
        have := H.pay j hj
        rw [min_eq_right (by linarith), min_eq_right (by linarith)]
      linarith
  · intro h k
    rw [sum_union H.disj, sum_union H.disj]
    have h1 := h k
    rcases le_total m k with hk | hk
    · have hx : ∑ i ∈ I, w i * min (x i) k = ∑ i ∈ I, w i * x i :=
        sum_congr rfl fun i hi => by rw [min_eq_left ((H.low i hi).1.trans hk)]
      have hy : ∑ i ∈ I, w i * min (y i) k = ∑ i ∈ I, w i * y i :=
        sum_congr rfl fun i hi => by rw [min_eq_left ((H.low i hi).2.trans hk)]
      have h2 : ∑ i ∈ J, w i * min (y i) k - ∑ i ∈ J, w i * min (x i) k ≤ ∑ i ∈ J, w i * y i - ∑ i ∈ J, w i * x i := by
        rw [← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_le_sum fun j hj => ?_
        rw [← mul_sub, ← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ (hJ j hj)
        have := (H.pay j hj).2
        rcases le_total (y j) k with h3 | h3
        · rw [min_eq_left h3, min_eq_left (this.trans h3)]
        · rw [min_eq_right h3]
          rcases le_total (x j) k with h4 | h4
          · rw [min_eq_left h4]; linarith
          · rw [min_eq_right h4]; linarith
      rw [hx, hy]; linarith
    · have h2 : ∑ i ∈ J, w i * min (y i) k = ∑ i ∈ J, w i * min (x i) k := sum_congr rfl fun j hj => by
        have := H.pay j hj
        rw [min_eq_right (by linarith), min_eq_right (by linarith)]
      rw [caps_eq I, caps_eq I]; linarith

theorem split_of_fails (H : Hearing I J w x y m) (hgt : ∑ i ∈ I, w i * y i < ∑ i ∈ I, w i * x i)
    (hf : ∃ k, shortfall I w y k < shortfall I w x k) : ¬ Sup (I ∪ J) w x y ∧ ¬ Sup (I ∪ J) w y x := by
  refine ⟨fun h => by obtain ⟨k, hk⟩ := hf; exact absurd ((hearing_iff H).1 h.1 k) (not_le.2 hk), fun h => ?_⟩
  have h1 := weak_iff_caps.1 h.1 m
  rw [sum_union H.disj, sum_union H.disj] at h1
  have h2 : ∑ i ∈ J, w i * min (y i) m = ∑ i ∈ J, w i * min (x i) m := sum_congr rfl fun j hj => by
    have := H.pay j hj
    rw [min_eq_right (by linarith), min_eq_right (by linarith)]
  have hx : ∑ i ∈ I, w i * min (x i) m = ∑ i ∈ I, w i * x i :=
    sum_congr rfl fun i hi => by rw [min_eq_left (H.low i hi).1]
  have hy : ∑ i ∈ I, w i * min (y i) m = ∑ i ∈ I, w i * y i :=
    sum_congr rfl fun i hi => by rw [min_eq_left (H.low i hi).2]
  linarith

theorem gain_of_cost (H : Hearing I J w x y m) (hc : ∃ j ∈ J, 0 < w j ∧ x j < y j) :
    ∑ i ∈ I, w i * y i < ∑ i ∈ I, w i * x i := by
  have hw := H.worth
  rw [sum_union H.disj, sum_union H.disj] at hw
  obtain ⟨j, hj, h1, h2⟩ := hc
  have : ∑ j ∈ J, w j * x j < ∑ j ∈ J, w j * y j :=
    sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (H.pay j hj).2 (H.pos j (mem_union_right _ hj)))
      ⟨j, hj, mul_lt_mul_of_pos_left h2 h1⟩
  linarith

theorem both_of_fails {W : World} {C : Contract W} {cap : W.Being → Prop} {hear none : C.Law} (H : Hearing I J w x y m)
    (hL : OnLots C (C.apgProfile cap (C.welfare hear)) (C.apgProfile cap (C.welfare none)) (I ∪ J) w x y)
    (hgt : ∑ i ∈ I, w i * y i < ∑ i ∈ I, w i * x i) (hf : ∃ k, shortfall I w y k < shortfall I w x k) :
    ¬ C.SuperiorAPG cap hear none ∧ ¬ C.SuperiorAPG cap none hear :=
  ⟨fun h => (split_of_fails H hgt hf).1 ((superiorP_iff hL).1 h),
    fun h => (split_of_fails H hgt hf).2 ((superiorP_iff hL.symm).1 h)⟩

omit [DecidableEq ι] in

theorem one_party_iff {a D : ℝ} (hD : 0 < D) {r r' : ι → ℝ} :
    (∀ k, shortfall I w (fun i => a - D * r' i) k ≤ shortfall I w (fun i => a - D * r i) k) ↔
      ∀ t, ∑ i ∈ I, w i * max (r' i - t) 0 ≤ ∑ i ∈ I, w i * max (r i - t) 0 := by
  have e : ∀ (r : ι → ℝ) t, shortfall I w (fun i => a - D * r i) (a - D * t) = D * ∑ i ∈ I, w i * max (r i - t) 0 := by
    intro r t
    unfold shortfall
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h1 : max (a - D * t - (a - D * r i)) 0 = D * max (r i - t) 0 := by
      rw [mul_max_of_nonneg _ _ hD.le, mul_zero, show a - D * t - (a - D * r i) = D * (r i - t) by ring]
    rw [h1]; ring
  constructor
  · intro h t
    have := h (a - D * t)
    rw [e, e] at this
    exact le_of_mul_le_mul_left this hD
  · intro h k
    have hk : k = a - D * ((a - k) / D) := by rw [mul_div_cancel₀ _ hD.ne']; ring
    rw [hk, e, e]
    exact mul_le_mul_of_nonneg_left (h _) hD.le

omit [DecidableEq ι] in

theorem one_party_of_le (hw : ∀ i ∈ I, 0 ≤ w i) {r r' : ι → ℝ} (h : ∀ i ∈ I, r' i ≤ r i) (t : ℝ) :
    ∑ i ∈ I, w i * max (r' i - t) 0 ≤ ∑ i ∈ I, w i * max (r i - t) 0 :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (max_le_max_right 0 (by linarith [h i hi])) (hw i hi)

theorem not_needed (t : ℝ) : ∑ i : Fin 2, (1 / 2 : ℝ) * max ((![1 / 4, 1 / 3] : Fin 2 → ℝ) i - t) 0 ≤
    ∑ i : Fin 2, (1 / 2 : ℝ) * max ((![1 / 2, 1 / 4] : Fin 2 → ℝ) i - t) 0 := by
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases max_cases (1 / 4 - t) 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases max_cases (1 / 3 - t) 0 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases max_cases (1 / 2 - t) 0 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h1, h3, h5] <;> linarith

theorem concentrated : ¬ Sup univ ![1 / 3, 1 / 3, 1 / 3, 1] ![-1, 0, 0, 10 - 1 / 12] ![-1 / 2, -1 / 2, -1 / 2, 10] ∧
    ¬ Sup univ ![1 / 3, 1 / 3, 1 / 3, 1] ![-1 / 2, -1 / 2, -1 / 2, 10] ![-1, 0, 0, 10 - 1 / 12] := by
  constructor
  · intro h
    have h1 := weak_iff_caps.1 h.1 (-1 / 2)
    simp only [Fin.sum_univ_four, Matrix.cons_val] at h1
    norm_num at h1
  · intro h
    have h1 := h.1.mean
    simp only [Fin.sum_univ_four, Matrix.cons_val] at h1
    norm_num at h1

end Hearing

section Burden

variable {a v D K q ρ : ℝ}

noncomputable def acq (a v K : ℝ) : Fin 3 → ℝ := ![a, v - K, v]

noncomputable def con (a v D K : ℝ) : Fin 3 → ℝ := ![a - D, v, v - K]

theorem sum3 (φ : ℝ → ℝ) (x : Fin 3 → ℝ) : ∑ i, (![1, q, ρ] : Fin 3 → ℝ) i * φ (x i) = φ (x 0) + q * φ (x 1) + ρ * φ (x 2) := by
  rw [Fin.sum_univ_three]; show 1 * _ + q * _ + ρ * _ = _; ring

theorem same_as (φ : ℝ → ℝ) (w N : ℝ) :
    NYDLimitsBurden.acqV φ w K q N = ∑ i, (![1, q, ρ] : Fin 3 → ℝ) i * φ (acq w w K i) + (N - 1 - q - ρ) * φ w ∧
      NYDLimitsBurden.convV φ w D K ρ N = ∑ i, (![1, q, ρ] : Fin 3 → ℝ) i * φ (con w w D K i) + (N - 1 - q - ρ) * φ w := by
  rw [sum3, sum3]
  unfold NYDLimitsBurden.acqV NYDLimitsBurden.convV acq con
  constructor
  · show _ = φ w + q * φ (w - K) + ρ * φ w + _; ring
  · show _ = φ (w - D) + q * φ w + ρ * φ (w - K) + _; ring

theorem acquit_caps : Weak univ ![1, q, ρ] (acq a v K) (con a v D K) ↔
    ∀ k, (q - ρ) * (min v k - min (v - K) k) ≤ min a k - min (a - D) k := by
  rw [weak_iff_caps]
  refine forall_congr' fun k => ?_
  rw [sum3 (fun x => min x k), sum3 (fun x => min x k)]
  show min (a - D) k + q * min v k + ρ * min (v - K) k ≤ min a k + q * min (v - K) k + ρ * min v k ↔ _
  constructor <;> intro h <;> linarith

theorem convict_caps : Weak univ ![1, q, ρ] (con a v D K) (acq a v K) ↔
    ∀ k, min a k - min (a - D) k ≤ (q - ρ) * (min v k - min (v - K) k) := by
  rw [weak_iff_caps]
  refine forall_congr' fun k => ?_
  rw [sum3 (fun x => min x k), sum3 (fun x => min x k)]
  show min a k + q * min (v - K) k + ρ * min v k ≤ min (a - D) k + q * min v k + ρ * min (v - K) k ↔ _
  constructor <;> intro h <;> linarith

theorem acquit_weak (hK : 0 < K) (hKD : K ≤ D) (hav : a ≤ v) (h : (q - ρ) * K ≤ D) :
    Weak univ ![1, q, ρ] (acq a v K) (con a v D K) := by
  refine acquit_caps.2 fun k => ?_
  have g0 : 0 ≤ min v k - min (v - K) k := sub_nonneg.2 (min_le_min_right k (by linarith))
  have h1 : K * ((q - ρ) * (min v k - min (v - K) k)) ≤ D * (min v k - min (v - K) k) := by nlinarith
  have h2 : D * (min v k - min (v - K) k) ≤ K * (min a k - min (a - D) k) := by
    rcases min_cases v k with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases min_cases (v - K) k with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
      rcases min_cases a k with ⟨e3, f3⟩ | ⟨e3, f3⟩ <;> rcases min_cases (a - D) k with ⟨e4, f4⟩ | ⟨e4, f4⟩ <;>
      rw [e1, e2, e3, e4] <;> nlinarith
  exact le_of_mul_le_mul_left (h1.trans h2) hK

theorem acquit_iff (hK : 0 < K) (hav : v ≤ a) (hlow : a - D ≤ v - K) :
    Weak univ ![1, q, ρ] (acq a v K) (con a v D K) ↔ (q - ρ) * K ≤ D - (a - v) := by
  rw [acquit_caps]
  constructor
  · intro h
    have := h v
    rw [min_self, min_eq_left (by linarith), min_eq_right hav, min_eq_left (by linarith)] at this
    linarith
  · intro h k
    rcases le_total k (v - K) with h1 | h1
    · rw [min_eq_right (by linarith), min_eq_right h1, sub_self, mul_zero]
      exact sub_nonneg.2 (min_le_min_right k (by linarith))
    · rw [min_eq_left h1, min_eq_left (hlow.trans h1)]
      rcases le_total k v with h2 | h2
      · rw [min_eq_right h2, min_eq_right (h2.trans hav)]

        have h3 : K * ((q - ρ) * (k - (v - K))) ≤ K * (k - (a - D)) := by
          have h4 := mul_le_mul_of_nonneg_right h (sub_nonneg.2 h1)
          nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hlow)]
        exact le_of_mul_le_mul_left h3 hK
      · rw [min_eq_left h2]
        have : v ≤ min a k := le_min hav h2
        nlinarith

theorem above_iff (hK : 0 < K) (hKD : K ≤ D) (h : D < (q - ρ) * K) :
    Sup univ ![1, q, ρ] (con a v D K) (acq a v K) ↔ v - K ≤ a - D := by
  constructor
  · intro hs
    by_contra hc
    push Not at hc
    have := convict_caps.1 hs.1 (v - K)
    rw [min_eq_right (show v - K ≤ v by linarith), min_self, min_eq_left hc.le, sub_self, mul_zero] at this
    have h2 : a - D < min a (v - K) := lt_min (by linarith) hc
    linarith
  · intro hle
    refine ⟨convict_caps.2 fun k => ?_, id, chooser_id, ?_⟩
    · have g0 : 0 ≤ min v k - min (v - K) k := sub_nonneg.2 (min_le_min_right k (by linarith))
      have h1 : D * (min v k - min (v - K) k) ≤ K * ((q - ρ) * (min v k - min (v - K) k)) := by nlinarith
      have h2 : K * (min a k - min (a - D) k) ≤ D * (min v k - min (v - K) k) := by
        rcases min_cases v k with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases min_cases (v - K) k with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
          rcases min_cases a k with ⟨e3, f3⟩ | ⟨e3, f3⟩ <;> rcases min_cases (a - D) k with ⟨e4, f4⟩ | ⟨e4, f4⟩ <;>
          rw [e1, e2, e3, e4] <;> nlinarith
      exact le_of_mul_le_mul_left (h2.trans h1) hK
    · rw [sum3, sum3]
      show a + q * (v - K) + ρ * v < a - D + q * v + ρ * (v - K)
      linarith

theorem above_split (hK : 0 < K) (hKD : K ≤ D) (h : D < (q - ρ) * K) (hlow : a - D < v - K) :
    ¬ Sup univ ![1, q, ρ] (con a v D K) (acq a v K) ∧ ¬ Sup univ ![1, q, ρ] (acq a v K) (con a v D K) := by
  refine ⟨fun hs => absurd ((above_iff hK hKD h).1 hs) (not_le.2 hlow), fun hs => ?_⟩
  have := hs.1.mean
  have e := sum3 (q := q) (ρ := ρ) id (acq a v K)
  have e' := sum3 (q := q) (ρ := ρ) id (con a v D K)
  simp only [id] at e e'
  rw [e, e'] at this
  have h' : a - D + q * v + ρ * (v - K) ≤ a + q * (v - K) + ρ * v := this
  linarith

noncomputable def lot (a v D K c : ℝ) : Fin 3 → ℝ := ![a - c * D, v - (1 - c) * K, v - c * K]

theorem lot_ends : lot a v D K 0 = acq a v K ∧ lot a v D K 1 = con a v D K := by
  constructor <;> funext i <;> fin_cases i <;> simp [lot, acq, con]

theorem lot_beats (hK : 0 < K) (hD : 0 < D) (hρ : 0 ≤ ρ) (h : D ≤ (q - ρ) * K) (hs : v - K < a) :
    ∃ c ∈ Set.Ioc (0 : ℝ) 1, Sup univ ![1, q, ρ] (lot a v D K c) (acq a v K) := by
  have hq : 0 < q := by nlinarith
  have hc0 : 0 < min (1 / 2) ((a - v + K) / (D + K)) := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hc1 : min (1 / 2) ((a - v + K) / (D + K)) ≤ 1 / 2 := min_le_left _ _
  have hc2 : min (1 / 2) ((a - v + K) / (D + K)) * (D + K) ≤ a - v + K := by
    rw [← le_div_iff₀ (by linarith)]; exact min_le_right _ _
  generalize min (1 / 2) ((a - v + K) / (D + K)) = c at hc0 hc1 hc2
  refine ⟨c, ⟨hc0, by linarith⟩, AmountDue.sup_of_separated (m := v - (1 - c) * K) ?_ ?_ ?_ ?_ ⟨1, mem_univ _, hq, ?_⟩⟩
  · intro i _; fin_cases i
    exacts [zero_le_one, hq.le, hρ]
  · intro i _ hi
    fin_cases i
    · show v - (1 - c) * K ≤ a - c * D; nlinarith
    · exact le_rfl
    · show v - (1 - c) * K ≤ v - c * K; nlinarith
  · intro i _ hi
    fin_cases i
    · exact absurd (show a < a - c * D from hi) (not_lt.2 (by nlinarith))
    · exact le_rfl
    · exact absurd (show v < v - c * K from hi) (not_lt.2 (by nlinarith))
  · have e := sum3 (q := q) (ρ := ρ) id (acq a v K)
    have e' := sum3 (q := q) (ρ := ρ) id (lot a v D K c)
    simp only [id] at e e'
    rw [e, e']
    show a + q * (v - K) + ρ * v ≤ a - c * D + q * (v - (1 - c) * K) + ρ * (v - c * K)
    nlinarith
  · show v - K < v - (1 - c) * K; nlinarith

theorem lot_not (hK : 0 < K) (hD : 0 < D) (hs : a ≤ v - K) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ¬ Sup univ ![1, q, ρ] (lot a v D K c) (acq a v K) := by
  intro h
  rcases eq_or_lt_of_le hc.1 with rfl | hc0
  · rw [lot_ends.1] at h; exact not_sup_self h
  have h1 := weak_iff_caps.1 h.1 a
  rw [sum3 (fun x => min x a), sum3 (fun x => min x a)] at h1
  have h2 : min a a + q * min (v - K) a + ρ * min v a ≤ min (a - c * D) a + q * min (v - (1 - c) * K) a + ρ * min (v - c * K) a := h1
  have h3 : a ≤ v - (1 - c) * K := by nlinarith [mul_nonneg hc.1 hK.le]
  have h4 : a ≤ v - c * K := by nlinarith [mul_nonneg (sub_nonneg.2 hc.2) hK.le]
  rw [min_self, min_eq_right hs, min_eq_right (by linarith), min_eq_right h3, min_eq_right h4,
    min_eq_left (by nlinarith)] at h2
  nlinarith

theorem lots_above (hK : 0 < K) (hD : 0 < D) (h : D < q * K) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (∀ c' ∈ Set.Icc (0 : ℝ) 1, ¬ Sup univ ![1, q] (lev (fun c => a - D * c) (fun c => v - K * (1 - c)) c')
      (lev (fun c => a - D * c) (fun c => v - K * (1 - c)) c)) ↔ AveragedConvictions.bar a D v K ≤ c := by
  have hb := AveragedConvictions.bar_mem (wA := a) (s := D) (wV := v) (h := K)
  have hq : 0 < q * 1 := by nlinarith
  have hsh := AveragedConvictions.lots_shape (S := Set.Icc 0 1) (χA := 1) (χV := 1) (wA := a) (wV := v) (p := q) (m := 1) hD hK one_pos hq
    subset_rfl ⟨zero_le_one, le_rfl⟩ hb (Or.inr ⟨by linarith, rfl⟩)
  rw [mul_one] at hsh
  rw [LevelRange.menu_iff hsh hc, min_eq_right hb.2, max_eq_left hb.2]
  exact and_iff_left hc.2

theorem lot_level {p : ℝ} (hK : 0 < K) (hp : 0 < p) : AveragedConvictions.bar a (K / p) a K = p / (1 + p) := by
  unfold AveragedConvictions.bar
  have e : (a - a + K) / (K / p + K) = p / (1 + p) := by rw [sub_self, zero_add]; field_simp
  rw [e, min_eq_right ((div_le_one (by linarith)).2 (by linarith)), max_eq_right (div_nonneg hp.le (by linarith))]

variable {W : World} {C : Contract W} {lC lA : C.Law} {compt : C.State → W.Being → Prop} {t : ℝ}

theorem above_kept (hK : 0 < K) (hKD : K ≤ D) (h : D < (q - ρ) * K) (hlow : a - D < v - K)
    (hC : lC ∈ C.feasible) (hA : lA ∈ C.feasible)
    (hL : OnLots C (C.welfare lC) (C.welfare lA) univ ![1, q, ρ] (con a v D K) (acq a v K))
    (hF : FreedomTest C compt lC) (hfA : ∀ b x, C.free lA b x) (hR : RightsTest C lC ↔ RightsTest C lA) (hfl : Floor C t lA) :
    (C.JustifiedWithin {lC, lA} lC ∧ C.JustifiedWithin {lC, lA} lA) ∧
    (¬ Floor C t lC → (¬ SuperiorP C (negS C lC) (negS C lA) → OrderOfDecision C id {lC, lA} compt t = {lA}) ∧
      (SuperiorP C (negS C lC) (negS C lA) → OrderOfDecision C id {lC, lA} compt t = {lC, lA})) ∧
    (Floor C t lC → (SuperiorP C (negS C lC) (negS C lA) → OrderOfDecision C id {lC, lA} compt t = {lC}) ∧
      (SuperiorP C (negS C lA) (negS C lC) → OrderOfDecision C id {lC, lA} compt t = {lA}) ∧
      (¬ SuperiorP C (negS C lC) (negS C lA) → ¬ SuperiorP C (negS C lA) (negS C lC) →
        OrderOfDecision C id {lC, lA} compt t = {lC, lA})) := by
  obtain ⟨n1, n2⟩ := above_split (a := a) (v := v) hK hKD h hlow

  have s1 : ¬ PrefersP C (C.welfare lA) (C.welfare lC) := fun hp => by
    have := ((prefersP_iff hL.symm).1 hp).mean
    have e := sum3 (q := q) (ρ := ρ) id (acq a v K)
    have e' := sum3 (q := q) (ρ := ρ) id (con a v D K)
    simp only [id] at e e'
    rw [e, e'] at this
    have h' : a - D + q * v + ρ * (v - K) ≤ a + q * (v - K) + ρ * v := this
    linarith
  have s2 : ¬ PrefersP C (C.welfare lC) (C.welfare lA) := fun hp => by
    have := convict_caps.1 ((prefersP_iff hL).1 hp) (v - K)
    rw [min_eq_right (show v - K ≤ v by linarith), min_self, min_eq_left hlow.le, sub_self, mul_zero] at this
    have h2 : a - D < min a (v - K) := lt_min (by linarith) hlow
    linarith
  obtain ⟨k1, k2, k3⟩ := CrossingLottery.curb_freedom_passes (t := t) hF hfA hR
  refine ⟨⟨(within_pair hC hA).2 fun hs => n2 ((superior_iff hL.symm).1 hs), ?_⟩, fun hn => ⟨fun hs => ?_, fun hs => ?_⟩,
    fun hy => ⟨fun hs => (k1 hs s1).1 (Or.inl hy), fun hs => (k2 hs s2).1 (Or.inl hfl),
      fun h1 h2 => (k3 h1 h2).1 (iff_of_true hy hfl)⟩⟩
  · rw [Set.pair_comm]; exact (within_pair hA hC).2 fun hs => n1 ((superior_iff hL).1 hs)
  · by_cases h2 : SuperiorP C (negS C lA) (negS C lC)
    · exact (k2 h2 s2).1 (Or.inl hfl)
    · exact (k3 hs h2).2.2 hfl hn
  · exact (k1 hs s1).2 hfl hn

end Burden

namespace Example

open Checks.TwoOffices (world)

noncomputable def tab (o : ℝ) (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  (if l then ![-2, 0, 0, 0, o] else ![0, -1, -1, -1, o]) b

noncomputable abbrev cB (o : ℝ) : Contract world := SmallTable.mk (tab o)

theorem lots (o : ℝ) : OnLots (cB o) ((cB o).welfare true) ((cB o).welfare false) univ ![1, 3, 0] (con 0 0 2 1) (acq 0 0 1) := by
  refine ⟨fun _ => 3, fun _ φ => 3 * φ o, Filter.Eventually.of_forall fun T => ⟨by norm_num, fun φ => ⟨?_, ?_⟩⟩⟩
  · rw [SmallTable.valueP_eq, sum3]
    simp [Fin.sum_univ_five, tab, con]; ring
  · rw [SmallTable.valueP_eq, sum3]
    simp [Fin.sum_univ_five, tab, acq]; ring

theorem suffering (o : ℝ) : ¬ SuperiorP (cB o) (negS (cB o) true) (negS (cB o) false) ∧
    ¬ SuperiorP (cB o) (negS (cB o) false) (negS (cB o) true) := by
  have hs : OnLots (cB o) (negS (cB o) true) (negS (cB o) false) univ ![1, 3, 0] (con 0 0 2 1) (acq 0 0 1) := by
    rw [SmallTable.negS_eq, SmallTable.negS_eq]
    refine ⟨fun _ => 3, fun _ φ => 3 * φ (min o 0), Filter.Eventually.of_forall fun T => ⟨by norm_num, fun φ => ⟨?_, ?_⟩⟩⟩
    · rw [SmallTable.valueP_eq, sum3]
      simp [Fin.sum_univ_five, tab, con]; ring
    · rw [SmallTable.valueP_eq, sum3]
      simp [Fin.sum_univ_five, tab, acq]; ring
  obtain ⟨h1, h2⟩ := above_split (a := 0) (v := 0) (D := 2) (K := 1) (q := 3) (ρ := 0) one_pos one_le_two (by norm_num) (by norm_num)
  exact ⟨fun h => h1 ((superiorP_iff hs).1 h), fun h => h2 ((superiorP_iff hs.symm).1 h)⟩

theorem kept (compt : Fin 3 → Fin 5 → Prop) (o : ℝ) :
    ((cB o).JustifiedWithin {true, false} true ∧ (cB o).JustifiedWithin {true, false} false) ∧
    (-1 ≤ o → OrderOfDecision (cB o) id {true, false} compt (-1) = {false}) ∧
    (o ≤ -2 → OrderOfDecision (cB o) id {true, false} compt o = {true, false}) := by
  obtain ⟨n1, n2⟩ := suffering o
  have key := fun t hfl => above_kept (C := cB o) (compt := compt) (t := t) (a := 0) (v := 0) (D := 2) (K := 1) (q := 3) (ρ := 0)
    (lC := true) (lA := false) one_pos one_le_two (by norm_num) (by norm_num) (Set.mem_univ _) (Set.mem_univ _) (lots o)
    (freedomTest_of_free _ fun _ _ => trivial) (fun _ _ => trivial) (iff_of_true (SmallTable.rights _) (SmallTable.rights _)) hfl
  have low : ∀ t, t ≤ -1 → t ≤ o → Floor (cB o) t false := fun t h1 h2 s b => by
    show t ≤ tab o false s b
    fin_cases b <;> simp [tab] <;> linarith
  refine ⟨(key (min (-1) o) (low _ (min_le_left _ _) (min_le_right _ _))).1, fun ho => ?_, fun ho => ?_⟩
  · refine ((key (-1) (low _ le_rfl ho)).2.1 fun h => ?_).1 n1
    have h0 : (-1 : ℝ) ≤ tab o true 0 0 := h (0 : Fin 3) (0 : Fin 5)
    simp [tab] at h0
  · refine ((key o (low _ (by linarith) le_rfl)).2.2 fun s b => ?_).2.2 n1 n2
    show o ≤ tab o true s b
    fin_cases b <;> simp [tab] <;> linarith

end Example

end Lex.HearingBurden
