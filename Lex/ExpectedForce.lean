import Lex.FiniteLots
import Lex.DueProcess
import Lex.SmallTable

namespace Lex.ExpectedForce

open Finset Contract FiniteLots

variable {ι : Type*} {P : Finset ι} {v c : ι → ℝ} {a b h q p s w A D u e : ℝ}

theorem accepted_iff (hv : ∀ i ∈ P, 0 ≤ v i) (hc : ∀ i ∈ P, 0 ≤ c i) (hq : 0 ≤ q) (hh : 0 ≤ h)
    (some_loss : ∃ i ∈ P, 0 < v i ∧ 0 < c i) :
    (∀ φ, Chooser φ → ∑ i ∈ P, v i * (φ a - φ (a - c i)) ≤ q * (φ b - φ (b - h))) ↔
      (∀ i ∈ P, 0 < v i → 0 < c i → b - h ≤ a - c i) ∧ ∑ i ∈ P, v i * c i ≤ q * min h (a - (b - h)) := by
  constructor
  · intro H
    have low : ∀ i ∈ P, 0 < v i → 0 < c i → b - h ≤ a - c i := by
      intro i hi hvi hci
      by_contra hlt
      rw [not_le] at hlt
      have h1 := H _ (chooser_min (min a (b - h)))
      have hk : a - c i < min a (b - h) := lt_min (by linarith) hlt
      have e1 : min a (min a (b - h)) = min a (b - h) := min_eq_right (min_le_left _ _)
      have e2 : min b (min a (b - h)) = min a (b - h) := min_eq_right ((min_le_right _ _).trans (by linarith))
      have e3 : min (b - h) (min a (b - h)) = min a (b - h) := min_eq_right (min_le_right _ _)
      simp only [e1, e2, e3, sub_self, mul_zero] at h1
      refine absurd h1 (not_le.2 (sum_pos' (fun j hj => mul_nonneg (hv j hj) (sub_nonneg.2 (min_le_right _ _)))
        ⟨i, hi, mul_pos hvi ?_⟩))
      rw [min_eq_left hk.le]
      exact sub_pos.2 hk
    refine ⟨low, ?_⟩
    obtain ⟨i, hi, hvi, hci⟩ := some_loss
    have hl := low i hi hvi hci
    have t1 : ∑ i ∈ P, v i * c i ≤ q * h := by
      have := H id chooser_id
      simpa using this
    have t2 : ∑ i ∈ P, v i * c i ≤ q * (a - (b - h)) := by
      have h1 := H _ (chooser_min a)
      have e : ∀ j ∈ P, v j * (min a a - min (a - c j) a) = v j * c j := fun j hj => by
        rw [min_self, min_eq_left (by linarith [hc j hj] : a - c j ≤ a)]; ring
      rw [sum_congr rfl e, min_eq_left (by linarith : b - h ≤ a)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [min_le_right b a]) hq)
    rcases le_total h (a - (b - h)) with g | g
    · rwa [min_eq_left g]
    · rwa [min_eq_right g]
  · rintro ⟨low, tot⟩ φ hφ
    obtain ⟨i₀, hi₀, hv₀, hc₀⟩ := some_loss
    have hS : 0 < ∑ i ∈ P, v i * c i :=
      sum_pos' (fun j hj => mul_nonneg (hv j hj) (hc j hj)) ⟨i₀, hi₀, mul_pos hv₀ hc₀⟩
    have hm : b - h + min h (a - (b - h)) ≤ a := by linarith [min_le_right h (a - (b - h))]
    have hmb : b - h + min h (a - (b - h)) ≤ b := by linarith [min_le_left h (a - (b - h))]
    generalize min h (a - (b - h)) = d at tot hm hmb
    have hd : 0 < d := by
      by_contra hn
      linarith [mul_nonpos_of_nonneg_of_nonpos hq (not_lt.1 hn)]
    have hmono : 0 ≤ φ (b - h + d) - φ (b - h) := sub_nonneg.2 (hφ.1 (by linarith))
    have step : ∀ i ∈ P, v i * (φ a - φ (a - c i)) * d ≤ v i * c i * (φ (b - h + d) - φ (b - h)) := by
      intro i hi
      rcases (hv i hi).eq_or_lt with e | hvi
      · rw [← e]; simp
      rcases (hc i hi).eq_or_lt with e | hci
      · rw [← e]; simp
      have := Chooser.secant_le' hφ (x₁ := b - h) (y₁ := b - h + d) (x₂ := a - c i) (y₂ := a) (by linarith)
        (by linarith) (low i hi hvi hci) hm
      have := mul_le_mul_of_nonneg_left this hvi.le
      calc v i * (φ a - φ (a - c i)) * d = v i * ((φ a - φ (a - c i)) * (b - h + d - (b - h))) := by ring
        _ ≤ v i * ((φ (b - h + d) - φ (b - h)) * (a - (a - c i))) := this
        _ = _ := by ring
    have sum_step : (∑ i ∈ P, v i * (φ a - φ (a - c i))) * d ≤ q * (φ (b - h + d) - φ (b - h)) * d := by
      rw [sum_mul]
      refine (sum_le_sum step).trans ?_
      rw [← sum_mul]
      calc (∑ i ∈ P, v i * c i) * (φ (b - h + d) - φ (b - h)) ≤ q * d * (φ (b - h + d) - φ (b - h)) :=
            mul_le_mul_of_nonneg_right tot hmono
        _ = _ := by ring
    refine (le_of_mul_le_mul_right sum_step hd).trans (mul_le_mul_of_nonneg_left ?_ hq)
    exact sub_le_sub_right (hφ.1 hmb) _

theorem force_iff {v : ℝ} (hu : 0 < u) (hp : 0 < p) (hp1 : p ≤ 1) (hD : 0 < D) (hw : 0 ≤ w) (hwD : w ≤ D) (hv : 0 ≤ v)
    (hs : 0 ≤ s) (hA : 0 ≤ A) :
    (∀ φ, Chooser φ → u * (p * (φ a - φ (a - D)) + (1 - p) * (φ a - φ (a - w))) ≤ v * (s * (φ b - φ (b - A)))) ↔
      b - A ≤ a - D ∧ u * (p * D + (1 - p) * w) ≤ v * s * min A (a - (b - A)) := by
  have key := accepted_iff (P := (univ : Finset (Fin 2))) (v := ![u * p, u * (1 - p)]) (c := ![D, w]) (a := a) (b := b)
    (h := A) (q := v * s)
    (fun i _ => by fin_cases i; exacts [(mul_pos hu hp).le, mul_nonneg hu.le (by linarith)])
    (fun i _ => by fin_cases i; exacts [hD.le, hw]) (mul_nonneg hv hs) hA ⟨0, mem_univ _, mul_pos hu hp, hD⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at key
  have e1 : (∀ φ, Chooser φ → u * (p * (φ a - φ (a - D)) + (1 - p) * (φ a - φ (a - w))) ≤
      v * (s * (φ b - φ (b - A)))) ↔
      ∀ φ, Chooser φ → u * p * (φ a - φ (a - D)) + u * (1 - p) * (φ a - φ (a - w)) ≤ v * s * (φ b - φ (b - A)) :=
    forall₂_congr fun φ _ => by constructor <;> intro H <;> linarith
  rw [e1, key]
  have e2 : u * p * D + u * (1 - p) * w = u * (p * D + (1 - p) * w) := by ring
  rw [e2]
  refine and_congr_left fun _ => ⟨fun H => H 0 (mem_univ _) (mul_pos hu hp) hD, fun H i _ _ _ => ?_⟩
  fin_cases i
  · exact H
  · exact H.trans (by show a - D ≤ a - w; linarith)

theorem false_claims_iff {v : ℝ} (hu : 0 < u) (hp : 0 < p) (hp1 : p ≤ 1) (hD : 0 < D) (hw : 0 ≤ w) (hwD : w ≤ D)
    (hv : 0 ≤ v) (hs : 0 ≤ s) (hA : 0 ≤ A) (he : e ≤ 1) :
    (∀ φ, Chooser φ → u * (p * (φ a - φ (a - D)) + (1 - p) * (φ a - φ (a - w))) ≤
        v * ((1 - e) * s * (φ b - φ (b - A)))) ↔
      b - A ≤ a - D ∧ u * (p * D + (1 - p) * w) ≤ v * ((1 - e) * s) * min A (a - (b - A)) :=
  force_iff hu hp hp1 hD hw hwD hv (mul_nonneg (by linarith) hs) hA

theorem innocents_iff {v r : ℝ} (hu : 0 < u) (hp : 0 < p) (hp1 : p ≤ 1) (hD : 0 < D) (hw : 0 ≤ w) (hwD : w ≤ D)
    (hr : 0 ≤ r) (hv : 0 ≤ v) (hs : 0 ≤ s) (hA : 0 ≤ A) :
    (∀ φ, Chooser φ → u * (p * (φ a - φ (a - D)) + (1 - p) * (φ a - φ (a - w))) + r * (φ a - φ (a - D)) ≤
        v * (s * (φ b - φ (b - A)))) ↔
      b - A ≤ a - D ∧ u * (p * D + (1 - p) * w) + r * D ≤ v * s * min A (a - (b - A)) := by
  have hu' : 0 < u + r := by linarith
  have key := force_iff (u := u + r) (p := (u * p + r) / (u + r)) (a := a) (b := b) (w := w) hu'
    (div_pos (by linarith [mul_pos hu hp]) hu') ((div_le_one hu').2 (by linarith [mul_le_of_le_one_right hu.le hp1]))
    hD hw hwD hv hs hA
  have e : ∀ x y : ℝ, (u + r) * ((u * p + r) / (u + r) * x + (1 - (u * p + r) / (u + r)) * y) =
      u * (p * x + (1 - p) * y) + r * x := fun x y => by field_simp; ring
  simp only [e] at key
  exact key

theorem permission_iff {x g k b D d : ℝ} (h : 0 < g + k * D) :
    0 < x * g - ((1 - x) * k + b) * D - d ↔ ((k + b) * D + d) / (g + k * D) < x := by
  rw [div_lt_iff₀ h]
  constructor <;> intro H <;> linarith

theorem averaged_iff {v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hs : 0 ≤ s) (hA : 0 ≤ A) (hL : 0 < p * D + (1 - p) * w) :
    (∀ φ, Chooser φ → u * (φ a - φ (a - (p * D + (1 - p) * w))) ≤ v * (φ (b - (1 - s) * A) - φ (b - A))) ↔
      b - A ≤ a - (p * D + (1 - p) * w) ∧ u * (p * D + (1 - p) * w) ≤ v * min (s * A) (a - (b - A)) := by
  have key := accepted_iff (P := (univ : Finset (Fin 1))) (v := fun _ => u) (c := fun _ => p * D + (1 - p) * w) (a := a)
    (b := b - (1 - s) * A) (h := s * A) (q := v) (fun _ _ => hu.le) (fun _ _ => hL.le) hv (mul_nonneg hs hA)
    ⟨0, mem_univ _, hu, hL⟩
  have e : b - (1 - s) * A - s * A = b - A := by ring
  simp only [Fin.sum_univ_one, e] at key
  rw [key]
  exact and_congr_left fun _ => ⟨fun H => H 0 (mem_univ _) hu hL, fun H _ _ _ _ => H⟩

theorem not_required {v : ℝ} (hu : 0 < u) (hp : 0 < p) (hp1 : p ≤ 1) (hD : 0 < D) (hw : 0 ≤ w) (hwD : w ≤ D) (hv : 0 ≤ v)
    (hs : 0 ≤ s) (hA : 0 ≤ A) (shallow : A < D) :
    ¬ ∀ φ, Chooser φ → u * (p * (φ a - φ (a - D)) + (1 - p) * (φ a - φ (a - w))) ≤ v * (s * (φ a - φ (a - A))) :=
  fun H => by linarith [((force_iff hu hp hp1 hD hw hwD hv hs hA).1 H).1]

theorem cap_loss (hd : 0 ≤ d) (k : ℝ) :
    min a k - min (a - d) k = if a ≤ k then d else if a - d ≤ k then k - (a - d) else 0 := by
  split_ifs with h1 h2
  · rw [min_eq_left h1, min_eq_left (by linarith)]; ring
  · rw [min_eq_right (not_le.1 h1).le, min_eq_left h2]
  · rw [min_eq_right (not_le.1 h1).le, min_eq_right (not_le.1 h2).le]; ring

theorem ban_iff {v : ℝ} (hu : 0 < u) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hw : 0 ≤ w) (hwA : w ≤ A) (hAD : A ≤ D) (hv : 0 ≤ v)
    (hs : 0 ≤ s) :
    (∀ φ, Chooser φ → v * (s * (φ a - φ (a - A))) ≤ u * (p * (φ a - φ (a - D)) + (1 - p) * (φ a - φ (a - w)))) ↔
      v * s * A ≤ u * (p * D + (1 - p) * w) ∧ v * s * (A - w) ≤ u * p * (D - w) := by
  have hA : 0 ≤ A := hw.trans hwA
  have hD : 0 ≤ D := hA.trans hAD
  have hvs : 0 ≤ v * s := mul_nonneg hv hs
  have hup : 0 ≤ u * p := mul_nonneg hu.le hp
  have huq : 0 ≤ u * (1 - p) := mul_nonneg hu.le (by linarith)
  have conv : (∀ φ, Chooser φ → v * (s * (φ a - φ (a - A))) ≤
      u * (p * (φ a - φ (a - D)) + (1 - p) * (φ a - φ (a - w)))) ↔
      ∀ k, v * s * (min a k - min (a - A) k) ≤
        u * p * (min a k - min (a - D) k) + u * (1 - p) * (min a k - min (a - w) k) := by
    have := weak_iff_caps (P := (univ : Finset (Fin 3))) (w := ![v * s, u * p, u * (1 - p)]) (x := ![a - A, a, a])
      (y := ![a, a - D, a - w])
    unfold Weak at this
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at this
    constructor
    · intro H k
      have := this.1 (fun φ hφ => by linarith [H φ hφ]) k
      linarith
    · intro H φ hφ
      have := this.2 (fun k => by linarith [H k]) φ hφ
      linarith
  rw [conv]
  simp only [cap_loss hA, cap_loss hD, cap_loss hw]
  constructor
  · intro H
    have h1 := H a
    have h2 := H (a - w)
    refine ⟨by simp only [le_refl, ite_true] at h1; linarith, ?_⟩
    rcases hw.eq_or_lt with e | hw0
    · subst e
      simp only [sub_zero, le_refl, ite_true] at h2 ⊢
      linarith
    · simp only [(by linarith : ¬ a ≤ a - w), (by linarith : a - A ≤ a - w), (by linarith : a - D ≤ a - w), le_refl,
        ite_true, ite_false] at h2
      linarith
  · rintro ⟨h1, h2⟩ k
    by_cases k1 : a ≤ k
    · simp only [k1, ite_true]; linarith
    simp only [k1, ite_false]
    rw [not_le] at k1
    by_cases k4 : a - A ≤ k
    · rw [ite_eq_left k4, ite_eq_left (by linarith : a - D ≤ k)]
      by_cases k3 : a - w ≤ k
      · rw [ite_eq_left k3]
        rcases le_total (v * s) u with g | g
        · have := mul_le_mul_of_nonneg_right g (sub_nonneg.2 k3)
          nlinarith
        · have : (v * s - u) * (k - (a - w)) ≤ (v * s - u) * w :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          nlinarith
      · rw [ite_eq_right k3]
        rw [not_le] at k3
        rcases le_total (v * s) (u * p) with g | g
        · have h3 := mul_le_mul_of_nonneg_right g (sub_nonneg.2 k4)
          have h4 := mul_le_mul_of_nonneg_left (by linarith : k - (a - A) ≤ k - (a - D)) hup
          linarith
        · have : (v * s - u * p) * (k - (a - A)) ≤ (v * s - u * p) * (A - w) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          nlinarith
    · rw [ite_eq_right k4, ite_eq_right (by linarith : ¬ a - w ≤ k)]
      split_ifs with k2
      · linarith [mul_nonneg hup (sub_nonneg.2 k2)]
      · simp

theorem ban_iff_of_all_or_nothing {v : ℝ} (hu : 0 < u) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hA : 0 ≤ A) (hAD : A ≤ D) (hv : 0 ≤ v)
    (hs : 0 ≤ s) :
    (∀ φ, Chooser φ → v * (s * (φ a - φ (a - A))) ≤ u * (p * (φ a - φ (a - D)))) ↔ v * s * A ≤ u * (p * D) := by
  have := ban_iff (a := a) (w := 0) hu hp hp1 le_rfl hA hAD hv hs
  simp only [sub_zero, sub_self, mul_zero, add_zero] at this
  rw [this]
  exact ⟨fun H => H.1, fun H => ⟨H, by linarith⟩⟩

theorem permitted_iff {v : ℝ} (hu : 0 < u) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hA : 0 ≤ A) (hAD : A ≤ D) (hv : 0 ≤ v)
    (hs : 0 ≤ s) :
    (¬ ∀ φ, Chooser φ → v * (s * (φ a - φ (a - A))) ≤ u * (p * (φ a - φ (a - D)))) ↔ u * (p * D) < v * s * A := by
  rw [ban_iff_of_all_or_nothing hu hp hp1 hA hAD hv hs, not_le]

theorem force_superior_iff {W : World} {C : Contract W} {force ban : C.Law} {v : ℝ}
    (hL : OnLots C (C.welfare force) (C.welfare ban) (univ : Finset (Fin 4)) ![u * p, u * (1 - p), v * s, v * (1 - s)]
      ![a - D, a - w, b, b - A] ![a, a, b - A, b - A])
    (hu : 0 < u) (hp : 0 < p) (hp1 : p ≤ 1) (hD : 0 < D) (hw : 0 ≤ w) (hwD : w ≤ D) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (hA : 0 ≤ A) :
    C.Superior force ban ↔ (b - A ≤ a - D ∧ u * (p * D + (1 - p) * w) ≤ v * s * min A (a - (b - A))) ∧
      ∃ φ, Chooser φ ∧ u * (p * (φ a - φ (a - D)) + (1 - p) * (φ a - φ (a - w))) < v * (s * (φ b - φ (b - A))) := by
  rw [superior_iff hL, ← force_iff hu hp hp1 hD hw hwD hv hs hA]
  unfold Sup Weak
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons]
  refine and_congr (forall₂_congr fun φ _ => ?_) (exists_congr fun φ => and_congr_right fun _ => ?_)
  · constructor <;> intro H <;> linarith
  · constructor <;> intro H <;> linarith

theorem attack_is_wrong_measure : (1 / 40 * 32 : ℝ) < 1 ∧
    (∀ φ, Chooser φ → (1 : ℝ) * (1 / 2 * (φ 0 - φ (0 - 1))) ≤ 1 * (1 / 40 * (φ 0 - φ (0 - 32)))) ∧
    ∃ φ, Chooser φ ∧ (1 : ℝ) * (1 / 2 * (φ 0 - φ (0 - 1))) < 1 * (1 / 40 * (φ 0 - φ (0 - 32))) :=
  ⟨by norm_num, (ban_iff_of_all_or_nothing (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2 (by norm_num), id, chooser_id, by norm_num⟩

example : (∀ φ, Chooser φ → (1 : ℝ) * (1 / 4 * (φ 0 - φ (0 - 32)) + (1 - 1 / 4) * (φ 0 - φ (0 - 2))) ≤
      1 * (9 / 10 * (φ 0 - φ (0 - 32)))) ∧
    ∀ φ, Chooser φ → (1 : ℝ) * (1 / 4 * (φ 0 - φ (0 - 32)) + (1 - 1 / 4) * (φ 0 - φ (0 - 2))) ≤
      1 * ((1 - 1 / 2) * (9 / 10) * (φ 0 - φ (0 - 32))) :=
  ⟨(force_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2 (by norm_num),
    (false_claims_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)⟩

example : ∀ φ, Chooser φ → (1 : ℝ) * (φ 0 - φ (0 - (1 / 40 * 32 + (1 - 1 / 40) * 0))) ≤
    1 * (φ (0 - (1 - 9 / 10) * 1) - φ (0 - 1)) :=
  (averaged_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : (¬ ∀ φ, Chooser φ → (1 : ℝ) * (1 / 40 * (φ 0 - φ (0 - 32)) + (1 - 1 / 40) * (φ 0 - φ (0 - 0))) ≤
      1 * (9 / 10 * (φ 0 - φ (0 - 1)))) ∧
    ¬ ∀ φ, Chooser φ → (1 : ℝ) * (9 / 10 * (φ 0 - φ (0 - 1))) ≤ 1 * (1 / 40 * (φ 0 - φ (0 - 32))) :=
  ⟨not_required (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    (permitted_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      (by norm_num)⟩

example : ∀ φ, Chooser φ → (1 : ℝ) * (1 / 2 * (φ 0 - φ (0 - 1))) ≤
    1 * (1 / 10 * (φ 0 - φ (0 - 32)) + (1 - 1 / 10) * (φ 0 - φ (0 - 1 / 2))) :=
  (ban_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 (by norm_num)

def exForce (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l ∧ s = 0 then -32 else 0) else if b = 1 then (if l ∧ s ≠ 2 then 0 else -32) else 5

example : (SmallTable.mk exForce).Superior true false := by
  have hL : OnLots (SmallTable.mk exForce) ((SmallTable.mk exForce).welfare true) ((SmallTable.mk exForce).welfare false)
      (univ : Finset (Fin 4)) ![3 * (1 / 3), 3 * (1 - 1 / 3), 3 * (2 / 3), 3 * (1 - 2 / 3)]
      ![0 - 32, 0 - 0, 0, 0 - 32] ![0, 0, 0 - 32, 0 - 32] := by
    refine ⟨fun _ => 1, fun _ φ => 9 * φ 5, Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ?_⟩⟩
    rw [SmallTable.valueP_eq, SmallTable.valueP_eq]
    show ∑ s : Fin 3, ∑ b : Fin 5, φ (exForce true s b) = _ ∧ ∑ s : Fin 3, ∑ b : Fin 5, φ (exForce false s b) = _
    constructor <;> simp [Fin.sum_univ_succ, exForce] <;> norm_num <;> ring
  exact (force_superior_iff hL (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2 ⟨by norm_num, id, chooser_id, by norm_num⟩

example : (∀ φ, Chooser φ → 1 * (1 / 2 * (φ 0 - φ (0 - 32)) + (1 - 1 / 2) * (φ 0 - φ (0 - 0))) + 1 / 4 * (φ 0 - φ (0 - 32)) ≤
      1 * (1 * (φ 0 - φ (0 - 32)))) ∧
    ¬ ∀ φ, Chooser φ → 1 * (1 / 2 * (φ 0 - φ (0 - 32)) + (1 - 1 / 2) * (φ 0 - φ (0 - 0))) + 1 * (φ 0 - φ (0 - 32)) ≤
      1 * (1 * (φ 0 - φ (0 - 32))) :=
  ⟨(innocents_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num), fun h => by
    have := ((innocents_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h).2
    norm_num at this⟩

example : (0 : ℝ) < 9 / 10 * 1 - ((1 - 9 / 10) * (1 / 4) + 0) * 32 - 0 := (permission_iff (by norm_num)).2 (by norm_num)

end Lex.ExpectedForce
