import Lex.WeightedSides
import Lex.LossForLoss
import Lex.SmallTable

namespace Lex.MeansAgainstAttack

open Finset Contract WeightedSides

section Force

variable {W : World} {C : Contract W} {lF lN : C.Law} {r v : W.Being} {V : C.State → Prop} {Lr Lv c H : ℝ}

theorem force_measure_iff (s₀ : C.State) (h : LawSides C lF lN (fun _ => {r}) (only V v) (Lr - c) Lv Lr (Lv - H))
    (hc : 0 < c)
    (hH : 0 ≤ H) : C.Prefers lF lN ↔ Lv - H ≤ Lr - c ∧
      mass C (fun _ => ({r} : Finset W.Being)) * c ≤ mass C (only V v) * min H (H - (Lv - Lr)) := by
  have hm : 0 < mass C (fun _ => ({r} : Finset W.Being)) := mass_pos (s := s₀) (mem_singleton_self r)
  have e : min Lv Lr - (Lv - H) = min H (H - (Lv - Lr)) := by
    rw [← min_sub_sub_right]; congr 1 <;> ring
  rw [prefers_iff h hm (by linarith) (by linarith), sub_sub_cancel, e]

theorem force_measure_iff_of_high (s₀ : C.State) (h : LawSides C lF lN (fun _ => {r}) (only V v)
    (Lr - c) Lv Lr (Lv - H)) (hc : 0 < c)
    (hH : 0 ≤ H) (high : Lv ≤ Lr) (hcH : c ≤ H) : C.Prefers lF lN ↔
      mass C (fun _ => ({r} : Finset W.Being)) * c ≤ mass C (only V v) * H := by
  rw [force_measure_iff s₀ h hc hH, min_eq_left (by linarith)]
  exact and_iff_right (by linarith)

end Force

section Deaths

variable {W : World} {C : Contract W} {a b : C.Law} {F P : C.State → Finset W.Being} {D p₁ f₂ : ℝ}

theorem deaths_iff (h : LawSides C a b F P D p₁ f₂ D) (hF : 0 < mass C F) (hf : D < f₂) (hp : D ≤ p₁) :
    C.Prefers a b ↔ mass C F * (f₂ - D) ≤ mass C P * (p₁ - D) ∧ mass C F ≤ mass C P := by
  rw [prefers_iff h hF hf hp, and_iff_right le_rfl]
  rcases le_total p₁ f₂ with q | q
  · rw [min_eq_left q]
    refine ⟨fun k => ⟨k, ?_⟩, And.left⟩
    by_contra hn
    rw [not_le] at hn
    have h1 := mul_lt_mul_of_pos_right hn (sub_pos.2 hf)
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right q D) (mass_nonneg (C := C) P)]
  · rw [min_eq_right q, mul_le_mul_iff_left₀ (sub_pos.2 hf)]
    refine ⟨fun k => ⟨?_, k⟩, And.right⟩
    calc mass C F * (f₂ - D) ≤ mass C P * (f₂ - D) := mul_le_mul_of_nonneg_right k (sub_pos.2 hf).le
      _ ≤ mass C P * (p₁ - D) := mul_le_mul_of_nonneg_left (by linarith) (mass_nonneg P)

theorem deaths_iff_of_low (h : LawSides C a b F P D p₁ f₂ D) (hF : 0 < mass C F) (hf : D < f₂) (hl : f₂ ≤ p₁) :
    C.Prefers a b ↔ mass C F ≤ mass C P := by
  rw [deaths_iff h hF hf (hf.le.trans hl)]
  refine and_iff_right_of_imp fun k => ?_
  calc mass C F * (f₂ - D) ≤ mass C P * (f₂ - D) := mul_le_mul_of_nonneg_right k (sub_pos.2 hf).le
    _ ≤ mass C P * (p₁ - D) := mul_le_mul_of_nonneg_left (by linarith) (mass_nonneg P)

theorem deaths_refused (h : LawSides C a b F P D p₁ f₂ D) (hF : 0 < mass C F) (hf : D < f₂) (hp : D ≤ p₁)
    (hlt : mass C P < mass C F) : ¬ C.Prefers a b := fun k => absurd ((deaths_iff h hF hf hp).1 k).2 (not_le.2 hlt)

end Deaths

theorem notice_iff {o b f k s : ℝ} (hf : 0 ≤ f) (hk : 0 < k) (h0 : 0 ≤ s) :
    (∀ φ, Chooser φ → φ (b - f) + φ o ≤ s * φ b + (1 - s) * φ (b - f) + φ (o - k)) ↔
      b - f ≤ o - k ∧ k ≤ s * f ∧ k ≤ s * (o - (b - f)) := by
  have h := LossForLoss.loss_iff (p := 1) (q := s) (a := o) (b := b) (c := k) (h := f) one_pos h0 hk hf
  rw [one_mul] at h
  rw [← h]
  refine forall₂_congr fun φ _ => ?_
  constructor <;> intro H <;> linarith

theorem notice_iff_of_high {o b f k s : ℝ} (hf : 0 ≤ f) (hk : 0 ≤ k) (h0 : 0 ≤ s) (h1 : s ≤ 1) (high : b ≤ o) :
    (∀ φ, Chooser φ → φ (b - f) + φ o ≤ s * φ b + (1 - s) * φ (b - f) + φ (o - k)) ↔ k ≤ s * f := by
  rcases hk.lt_or_eq with hk | rfl
  · rw [notice_iff hf hk h0]
    refine ⟨fun H => H.2.1, fun H => ⟨?_, H, H.trans (mul_le_mul_of_nonneg_left (by linarith) h0)⟩⟩
    linarith [mul_le_mul_of_nonneg_right h1 hf]
  · refine iff_of_true (fun φ hφ => ?_) (mul_nonneg h0 hf)
    have := mul_nonneg h0 (sub_nonneg.2 (hφ.1 (by linarith : b - f ≤ b)))
    rw [sub_zero]
    linarith

section Sequence

variable {n j e l v a D : ℝ}

theorem sequence_iff (hn : 0 ≤ n) (hj : 0 ≤ j) (he : e ∈ Set.Icc (0 : ℝ) 1) (hl : l ∈ Set.Icc (0 : ℝ) 1) (hv : D < v)
    (ha : D ≤ a) :
    (∀ φ, Chooser φ → n * φ v + j * φ D ≤ n * (e * l * φ D + (1 - e * l) * φ v) +
        j * (e * (1 - l) * φ D + (1 - e * (1 - l)) * φ a)) ↔
      n * (e * l) * (v - D) ≤ j * (1 - e * (1 - l)) * (a - D) ∧ n * (e * l) ≤ j * (1 - e * (1 - l)) := by
  have hel := mul_nonneg he.1 hl.1
  have hq : 0 ≤ j * (1 - e * (1 - l)) := by
    refine mul_nonneg hj ?_
    linarith [mul_le_mul_of_nonneg_right he.2 (sub_nonneg.2 hl.2), hl.1]
  have hform : (∀ φ, Chooser φ → n * φ v + j * φ D ≤ n * (e * l * φ D + (1 - e * l) * φ v) +
        j * (e * (1 - l) * φ D + (1 - e * (1 - l)) * φ a)) ↔
      ∀ φ, Chooser φ → n * (e * l) * (φ v - φ (v - (v - D))) ≤ j * (1 - e * (1 - l)) * (φ a - φ (a - (a - D))) := by
    refine forall₂_congr fun φ _ => ?_
    rw [sub_sub_cancel, sub_sub_cancel]
    constructor <;> intro H <;> linarith
  rw [hform]
  rcases (mul_nonneg hn hel).lt_or_eq with hp | hp
  · rw [LossForLoss.loss_iff hp hq (sub_pos.2 hv) (sub_nonneg.2 ha), sub_sub_cancel, sub_sub_cancel,
      and_iff_right le_rfl, mul_le_mul_iff_left₀ (sub_pos.2 hv)]
  · refine iff_of_true (fun φ hφ => ?_) ⟨?_, ?_⟩
    · rw [← hp, zero_mul, sub_sub_cancel]
      exact mul_nonneg hq (sub_nonneg.2 (hφ.1 ha))
    · rw [← hp, zero_mul]; exact mul_nonneg hq (sub_nonneg.2 ha)
    · rw [← hp]; exact hq

theorem sequence_iff_of_low (hn : 0 ≤ n) (hj : 0 ≤ j) (he : e ∈ Set.Icc (0 : ℝ) 1) (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (hv : D < v) (low : v ≤ a) :
    (∀ φ, Chooser φ → n * φ v + j * φ D ≤ n * (e * l * φ D + (1 - e * l) * φ v) +
        j * (e * (1 - l) * φ D + (1 - e * (1 - l)) * φ a)) ↔ n * (e * l) ≤ j * (1 - e * (1 - l)) := by
  rw [sequence_iff hn hj he hl hv (hv.le.trans low)]
  refine and_iff_right_of_imp fun H => ?_
  have hq : 0 ≤ j * (1 - e * (1 - l)) := (mul_nonneg hn (mul_nonneg he.1 hl.1)).trans H
  exact (mul_le_mul_of_nonneg_right H (sub_pos.2 hv).le).trans (mul_le_mul_of_nonneg_left (by linarith) hq)

theorem sequence_of_time (hn : 0 ≤ n) (hj : 0 ≤ j) (he : e ∈ Set.Icc (0 : ℝ) 1) (hv : D < v) (ha : D ≤ a) :
    ∀ φ, Chooser φ → n * φ v + j * φ D ≤ n * (e * 0 * φ D + (1 - e * 0) * φ v) +
        j * (e * (1 - 0) * φ D + (1 - e * (1 - 0)) * φ a) := by
  have hq : 0 ≤ j * (1 - e * (1 - 0)) := mul_nonneg hj (by linarith [he.2])
  refine (sequence_iff hn hj he ⟨le_rfl, zero_le_one⟩ hv ha).2 ⟨?_, ?_⟩
  · rw [mul_zero, mul_zero, zero_mul]; exact mul_nonneg hq (sub_nonneg.2 ha)
  · rw [mul_zero, mul_zero]; exact hq

end Sequence

theorem defense_total_iff {s p A D w x y : ℝ} :
    (x - A) + y ≤ (s * x + (1 - s) * (x - A)) + (p * (y - D) + (1 - p) * (y - w)) ↔ p * D + (1 - p) * w ≤ s * A := by
  constructor <;> intro H <;> linarith

section Deposit

variable {q h A v m : ℝ}

theorem deposit_beats_leave_iff :
    (1 - q) * h - q * A ≤ (1 - q) * v * h - q * m * A ↔ (1 - q) * (1 - v) * h ≤ q * (1 - m) * A := by
  constructor <;> intro H <;> linarith

theorem deposit_beats_bar_iff : 0 ≤ (1 - q) * v * h - q * m * A ↔ q * m * A ≤ (1 - q) * v * h := sub_nonneg

theorem deposit_beats_both (hA : 0 < A) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (∃ q ∈ Set.Icc (0 : ℝ) 1, (1 - q) * A - q * A < (1 - q) * v * A - q * m * A ∧ 0 < (1 - q) * v * A - q * m * A) ↔
      m < v := by
  have e1 : ∀ q, ((1 - q) * v * A - q * m * A) - ((1 - q) * A - q * A) = A * (q * (2 - m - v) - (1 - v)) := fun q => by
    ring
  have e2 : ∀ q, (1 - q) * v * A - q * m * A = A * (v - q * (m + v)) := fun q => by ring
  constructor
  · rintro ⟨q, ⟨h0, h1⟩, H1, H2⟩
    have k1 : 0 < q * (2 - m - v) - (1 - v) := pos_of_mul_pos_right (by rw [← e1]; linarith) hA.le
    have k2 : 0 < v - q * (m + v) := pos_of_mul_pos_right (by rw [← e2]; exact H2) hA.le
    by_contra hn
    rw [not_lt] at hn
    rcases le_total q (1 / 2) with hq | hq
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 hn), mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hv1)]
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 hn), mul_nonneg (sub_nonneg.2 hq) hv0]
  · intro hmv
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · have : 0 < A * (1 / 2 * (2 - m - v) - (1 - v)) := mul_pos hA (by linarith)
      linarith [e1 (1 / 2)]
    · rw [e2]; exact mul_pos hA (by linarith)

end Deposit

def exForce (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then 8 else 10) else if b = 1 then (if l then 10 else if s = 2 then 10 else 6) else 5

theorem exForce_sides : LawSides (SmallTable.mk exForce) true false (fun _ => {(0 : Fin 5)})
    (only (C := SmallTable.mk exForce) (fun s : Fin 3 => s ≠ 2) (1 : Fin 5)) (10 - 2) 10 10 (10 - 4) := by
  refine ⟨fun s => ?_, fun s x hx => ?_, fun s x hx => ?_, fun s x hx => ?_, fun s x hx => ?_, fun s x h1 h2 => ?_⟩
  · rw [disjoint_singleton_left]; intro hx; exact absurd (mem_only.1 hx).2 (by decide)
  · obtain rfl := mem_singleton.1 hx; show exForce true s 0 = _; norm_num [exForce]
  · obtain ⟨-, rfl⟩ := mem_only.1 hx; show exForce true s 1 = _; norm_num [exForce]
  · obtain rfl := mem_singleton.1 hx; show exForce false s 0 = _; norm_num [exForce]
  · obtain ⟨hs, rfl⟩ := mem_only.1 hx; show exForce false s 1 = _
    have hs' : s ≠ (2 : Fin 3) := hs
    norm_num [exForce, hs']
  · have h0 : x ≠ (0 : Fin 5) := fun e => h1 (mem_singleton.2 e)
    show exForce true s x = exForce false s x
    unfold exForce
    rw [ite_eq_right h0, ite_eq_right h0]
    by_cases hx : x = (1 : Fin 5)
    · have hs : s = (2 : Fin 3) := by
        by_contra hs; exact h2 (mem_only.2 ⟨hs, hx⟩)
      rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hs]; norm_num
    · rw [ite_eq_right hx, ite_eq_right hx]

example : (SmallTable.mk exForce).Prefers true false := by
  refine (force_measure_iff_of_high (0 : Fin 3) exForce_sides (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2 ?_
  rw [mass_only]
  have e1 : mass (SmallTable.mk exForce) (fun _ => ({(0 : Fin 5)} : Finset (Fin 5))) = 3 := by
    show ∑ s : Fin 3, ∑ x ∈ ({(0 : Fin 5)} : Finset (Fin 5)), (1 : ℝ) * 1 = 3
    simp
  have e2 : WeightedSides.chanceOf (SmallTable.mk exForce) (fun s : Fin 3 => s ≠ 2) = 2 := by
    show ∑ s ∈ @filter (Fin 3) (fun s => s ≠ 2) (fun _ => Classical.propDecidable _) univ, (1 : ℝ) = 2
    rw [sum_filter, Fin.sum_univ_three]
    norm_num
  rw [e1, e2]
  show 3 * 2 ≤ 2 * (1 : ℝ) * 4
  norm_num

example : (∀ φ, Chooser φ → φ (8 - 4) + φ 10 ≤ 1 / 2 * φ 8 + (1 - 1 / 2) * φ (8 - 4) + φ (10 - 1)) ∧
    ¬ ∀ φ, Chooser φ → φ (8 - 4) + φ 10 ≤ 1 / 2 * φ 8 + (1 - 1 / 2) * φ (8 - 4) + φ (10 - 3) :=
  ⟨(notice_iff_of_high (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    fun H => absurd ((notice_iff_of_high (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 H)
      (by norm_num)⟩

example : ∀ φ, Chooser φ → 1 * φ 10 + 1 * φ 0 ≤ 1 * (1 / 1000 * (1 / 2) * φ 0 + (1 - 1 / 1000 * (1 / 2)) * φ 10) +
    1 * (1 / 1000 * (1 - 1 / 2) * φ 0 + (1 - 1 / 1000 * (1 - 1 / 2)) * φ 10) :=
  (sequence_iff_of_low (n := 1) (j := 1) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num,
    by norm_num⟩
    (by norm_num) (by norm_num)).2 (by norm_num)

example : (∀ φ, Chooser φ → 3 * φ 10 + 1 * φ 0 ≤ 3 * (1 / 2 * (1 / 2) * φ 0 + (1 - 1 / 2 * (1 / 2)) * φ 10) +
      1 * (1 / 2 * (1 - 1 / 2) * φ 0 + (1 - 1 / 2 * (1 - 1 / 2)) * φ 10)) ∧
    ¬ ∀ φ, Chooser φ → 4 * φ 10 + 1 * φ 0 ≤ 4 * (1 / 2 * (1 / 2) * φ 0 + (1 - 1 / 2 * (1 / 2)) * φ 10) +
      1 * (1 / 2 * (1 - 1 / 2) * φ 0 + (1 - 1 / 2 * (1 - 1 / 2)) * φ 10) :=
  ⟨(sequence_iff_of_low (n := 3) (j := 1) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)).2 (by norm_num),
    fun H => absurd ((sequence_iff_of_low (n := 4) (j := 1) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)).1 H) (by norm_num)⟩

example : ¬ ∀ φ, Chooser φ → 3 * φ 20 + 1 * φ 0 ≤ 3 * (1 / 2 * (1 / 2) * φ 0 + (1 - 1 / 2 * (1 / 2)) * φ 20) +
    1 * (1 / 2 * (1 - 1 / 2) * φ 0 + (1 - 1 / 2 * (1 - 1 / 2)) * φ 10) := fun H =>
  absurd ((sequence_iff (n := 3) (j := 1) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num,
      by norm_num⟩
    (by norm_num) (by norm_num)).1 H).1 (by norm_num)

example : (1 - 1 / 3) * 1 - 1 / 3 * 1 ≤ (1 - 1 / 3) * (9 / 10) * 1 - 1 / 3 * (1 / 10) * (1 : ℝ) ∧
    0 ≤ (1 - 1 / 3) * (9 / 10) * 1 - 1 / 3 * (1 / 10) * (1 : ℝ) :=
  ⟨deposit_beats_leave_iff.2 (by norm_num), deposit_beats_bar_iff.2 (by norm_num)⟩

def exDeaths (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l = true ∧ s = 0 then 0 else 8) else if b = 1 then (if l = false ∧ s ≠ 0 then 0 else 10) else 5

theorem exDeaths_sides : LawSides (SmallTable.mk exDeaths) true false
    (only (C := SmallTable.mk exDeaths) (fun s : Fin 3 => s = 0) (0 : Fin 5))
    (only (C := SmallTable.mk exDeaths) (fun s : Fin 3 => s ≠ 0) (1 : Fin 5)) 0 10 8 0 := by
  refine ⟨fun s => ?_, fun s x hx => ?_, fun s x hx => ?_, fun s x hx => ?_, fun s x hx => ?_, fun s x h1 h2 => ?_⟩
  · refine disjoint_left.2 fun x hx hy => ?_
    exact absurd ((mem_only.1 hx).2.symm.trans (mem_only.1 hy).2) (by decide)
  · obtain ⟨hs, rfl⟩ := mem_only.1 hx; show exDeaths true s 0 = _
    have hs' : s = (0 : Fin 3) := hs
    norm_num [exDeaths, hs']
  · obtain ⟨-, rfl⟩ := mem_only.1 hx; show exDeaths true s 1 = _; norm_num [exDeaths]
  · obtain ⟨-, rfl⟩ := mem_only.1 hx; show exDeaths false s 0 = _; norm_num [exDeaths]
  · obtain ⟨hs, rfl⟩ := mem_only.1 hx; show exDeaths false s 1 = _
    have hs' : s ≠ (0 : Fin 3) := hs
    norm_num [exDeaths, hs']
  · show exDeaths true s x = exDeaths false s x
    unfold exDeaths
    by_cases h0 : x = (0 : Fin 5)
    · have hs : s ≠ (0 : Fin 3) := fun hs => h1 (mem_only.2 ⟨hs, h0⟩)
      simp [h0, hs]
    · by_cases hx : x = (1 : Fin 5)
      · have hs : s = (0 : Fin 3) := by
          by_contra hs; exact h2 (mem_only.2 ⟨hs, hx⟩)
        simp [hx, hs]
      · simp [h0, hx]

theorem exDeaths_mass : mass (SmallTable.mk exDeaths) (only (C := SmallTable.mk exDeaths) (fun s : Fin 3 => s = 0)
      (0 : Fin 5)) = 1 ∧
    mass (SmallTable.mk exDeaths) (only (C := SmallTable.mk exDeaths) (fun s : Fin 3 => s ≠ 0) (1 : Fin 5)) = 2 := by
  constructor <;> rw [mass_only]
  · show (∑ s ∈ @filter (Fin 3) (fun s => s = 0) (fun _ => Classical.propDecidable _) univ, (1 : ℝ)) * 1 = 1
    rw [sum_filter, Fin.sum_univ_three]; norm_num
  · show (∑ s ∈ @filter (Fin 3) (fun s => s ≠ 0) (fun _ => Classical.propDecidable _) univ, (1 : ℝ)) * 1 = 2
    rw [sum_filter, Fin.sum_univ_three]; norm_num

example : (SmallTable.mk exDeaths).Prefers true false ∧ ¬ (SmallTable.mk exDeaths).Prefers false true := by
  have h := exDeaths_mass
  have hs := exDeaths_sides
  refine ⟨(deaths_iff_of_low hs (by rw [h.1]; norm_num) (by norm_num) (by norm_num)).2 (by rw [h.1, h.2]; norm_num), ?_⟩
  exact deaths_refused ⟨fun s => (hs.disj s).symm, hs.snd_v, hs.fst_v, hs.snd_u, hs.fst_u,
      fun s x h1 h2 => (hs.others s x h2 h1).symm⟩ (by rw [h.2]; norm_num) (by norm_num) (by norm_num)
    (by rw [h.1, h.2]; norm_num)

example : ∀ φ, Chooser φ → 3 * φ 100 + 1 * φ 0 ≤ 3 * (9 / 10 * 0 * φ 0 + (1 - 9 / 10 * 0) * φ 100) +
    1 * (9 / 10 * (1 - 0) * φ 0 + (1 - 9 / 10 * (1 - 0)) * φ 10) :=
  sequence_of_time (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)

example : ((20 : ℝ) - 10) + 20 ≤ (4 / 5 * 20 + (1 - 4 / 5) * (20 - 10)) +
    (1 / 10 * (20 - 40) + (1 - 1 / 10) * (20 - 2)) := defense_total_iff.2 (by norm_num)

example : ∃ q ∈ Set.Icc (0 : ℝ) 1, (1 - q) * 3 - q * 3 < (1 - q) * (9 / 10) * 3 - q * (1 / 10) * 3 ∧
    0 < (1 - q) * (9 / 10) * 3 - q * (1 / 10) * 3 :=
  (deposit_beats_both (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

end Lex.MeansAgainstAttack
