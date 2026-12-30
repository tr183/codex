import Lex.CoreOD
import Lex.PaidInstead
import Lex.SmallTable

namespace Lex.StrongerEvidence

open Finset Contract FiniteLots

section Schedule

variable {R : Type*} [Fintype R] [DecidableEq R] {g i S T : R → ℝ} {a b : R} {e cap : ℝ}

noncomputable def move (g i S : R → ℝ) (a b : R) (e : ℝ) (r : R) : ℝ :=
  S r + ((if r = b then e / (g b - i b) else 0) - if r = a then e / (g a - i a) else 0)

theorem sum_move (f : R → ℝ) : ∑ r, move g i S a b e r * f r =
    ∑ r, S r * f r + (e / (g b - i b) * f b - e / (g a - i a) * f a) := by
  simp only [move, add_mul, sub_mul, ite_mul, zero_mul, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ,
      ite_true]

theorem shift_dominates (he : 0 < e) (ha : i a < g a) (hb : i b < g b) (hlr : g a * i b < g b * i a) :
    ∑ r, move g i S a b e r * (g r - i r) = ∑ r, S r * (g r - i r) ∧
      ∑ r, move g i S a b e r * i r < ∑ r, S r * i r ∧ ∑ r, move g i S a b e r * g r < ∑ r, S r * g r := by
  have ha' := sub_pos.2 ha
  have hb' := sub_pos.2 hb
  have h1 : ∑ r, move g i S a b e r * (g r - i r) = ∑ r, S r * (g r - i r) := by
    rw [sum_move, div_mul_cancel₀ _ hb'.ne', div_mul_cancel₀ _ ha'.ne', sub_self, add_zero]
  have h2 : ∑ r, move g i S a b e r * i r < ∑ r, S r * i r := by
    rw [sum_move]
    have hk : e / (g b - i b) * i b - e / (g a - i a) * i a =
        e * (g a * i b - g b * i a) / ((g b - i b) * (g a - i a)) := by
      field_simp; ring
    have : e * (g a * i b - g b * i a) / ((g b - i b) * (g a - i a)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he (by linarith)) (mul_pos hb' ha')
    linarith
  refine ⟨h1, h2, ?_⟩
  simp only [mul_sub, sum_sub_distrib] at h1
  linarith

omit [Fintype R] in

theorem shift_within (hab : a ≠ b) (ha : i a < g a) (hb : i b < g b) (he : 0 ≤ e) (h1 : e ≤ S a * (g a - i a))
    (h2 : e ≤ (cap - S b) * (g b - i b)) (hS : ∀ r,
      S r ∈ Set.Icc 0 cap) (r : R) : move g i S a b e r ∈ Set.Icc 0 cap := by
  have ha' := sub_pos.2 ha
  have hb' := sub_pos.2 hb
  have k1 : e / (g a - i a) ≤ S a := (div_le_iff₀ ha').2 h1
  have k2 : e / (g b - i b) ≤ cap - S b := (div_le_iff₀ hb').2 h2
  have k3 : 0 ≤ e / (g a - i a) := div_nonneg he ha'.le
  have k4 : 0 ≤ e / (g b - i b) := div_nonneg he hb'.le
  unfold move
  by_cases hrb : r = b
  · have hra : r ≠ a := fun h => hab (h.symm.trans hrb)
    rw [ite_eq_left hrb, ite_eq_right hra, hrb]
    exact ⟨by linarith [(hS b).1], by linarith⟩
  · by_cases hra : r = a
    · rw [ite_eq_right hrb, ite_eq_left hra, hra]
      exact ⟨by linarith, by linarith [(hS a).2]⟩
    · rw [ite_eq_right hrb, ite_eq_right hra]
      simpa using hS r

theorem shift_exists (ha : i a < g a) (hb : i b < g b) (hlr : g a * i b < g b * i a) (hS : ∀ r, S r ∈ Set.Icc 0 cap)
    (hpos : 0 < S a) (hroom : S b < cap) : ∃ T : R → ℝ, (∀ r, T r ∈ Set.Icc 0 cap) ∧
      ∑ r, T r * (g r - i r) = ∑ r, S r * (g r - i r) ∧ ∑ r, T r * i r < ∑ r, S r * i r ∧
      ∑ r, T r * g r < ∑ r, S r * g r := by
  have hab : a ≠ b := fun h => by rw [h] at hlr; exact lt_irrefl _ hlr
  have he : 0 < min (S a * (g a - i a)) ((cap - S b) * (g b - i b)) :=
    lt_min (mul_pos hpos (sub_pos.2 ha)) (mul_pos (sub_pos.2 hroom) (sub_pos.2 hb))
  exact ⟨_, shift_within hab ha hb he.le (min_le_left _ _) (min_le_right _ _) hS, shift_dominates he ha hb hlr⟩

theorem blunt_off (ha : g a ≤ i a) (h0 : 0 ≤ g a) (hi : 0 < i a) (hpos : 0 < S a) :
    ∑ r, S r * (g r - i r) ≤ ∑ r, Function.update S a 0 r * (g r - i r) ∧
      ∑ r, Function.update S a 0 r * i r < ∑ r, S r * i r ∧ ∑ r, Function.update S a 0 r * g r ≤ ∑ r, S r * g r := by
  have key : ∀ f : R → ℝ, ∑ r, Function.update S a 0 r * f r = ∑ r, S r * f r - S a * f a := fun f => by
    have : ∀ r, Function.update S a 0 r * f r = S r * f r - if r = a then S a * f a else 0 := fun r => by
      by_cases h : r = a
      · rw [h, Function.update_self, ite_eq_left rfl]; ring
      · rw [Function.update_of_ne h, ite_eq_right h, sub_zero]
    simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [key, key, key]
  have h1 := mul_nonneg hpos.le (sub_nonneg.2 ha)
  refine ⟨by linarith, by linarith [mul_pos hpos hi], by linarith [mul_nonneg hpos.le h0]⟩

omit [DecidableEq R] in

theorem threshold_best {m : ℝ} (hm : 1 < m) (hT : ∀ r, T r ∈ Set.Icc 0 cap) (hhigh : ∀ r, m * i r < g r → S r = cap)
    (hlow : ∀ r, g r < m * i r → S r = 0) (hd : ∑ r, S r * (g r - i r) ≤ ∑ r, T r * (g r - i r)) :
    ∑ r, S r * i r ≤ ∑ r, T r * i r ∧ ∑ r, S r * g r ≤ ∑ r, T r * g r := by
  have h1 : ∑ r, (T r - S r) * (g r - m * i r) ≤ 0 := by
    refine sum_nonpos fun r _ => ?_
    rcases lt_trichotomy (g r) (m * i r) with h | h | h
    · rw [hlow r h, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos (hT r).1 (by linarith)
    · rw [h, sub_self, mul_zero]
    · rw [hhigh r h]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hT r).2]) (by linarith)
  have e1 : ∑ r, (T r - S r) * (g r - m * i r) = (∑ r, T r * g r - ∑ r, S r * g r) -
      m * (∑ r, T r * i r - ∑ r, S r * i r) := by
    simp only [mul_sub, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun r _ => by ring
  simp only [mul_sub, sum_sub_distrib] at hd
  rw [e1] at h1
  have h2 : 0 ≤ (m - 1) * (∑ r, T r * i r - ∑ r, S r * i r) := by linarith
  have h3 := nonneg_of_mul_nonneg_right h2 (sub_pos.2 hm)
  constructor <;> linarith

end Schedule

section InContract

variable {W : World} {C : Contract W} {R : Type} [Fintype R] [DecidableEq R] {cap : W.Being → Prop} {law : (R → ℝ) →
    C.Law}
  {g i S : R → ℝ} {top : ℝ} {kind : C.State → W.Being → Option Bool}

noncomputable def expected (g i S : R → ℝ) : Option Bool → ℝ
  | some true => ∑ r, S r * g r
  | some false => ∑ r, S r * i r
  | none => 0

structure Schedules (C : Contract W) (cap : W.Being → Prop) (law : (R → ℝ) → C.Law) (g i : R → ℝ) (top : ℝ)
    (kind : C.State → W.Being → Option Bool) : Prop where
  feasible : ∀ S, (∀ r, S r ∈ Set.Icc 0 top) → law S ∈ C.feasible
  alike : ∀ S T, (∀ r, S r ∈ Set.Icc 0 top) → (∀ r, T r ∈ Set.Icc 0 top) →
    ∑ r, S r * (g r - i r) = ∑ r, T r * (g r - i r) → ∀ s b,
      C.apgProfile cap (C.welfare (law S)) s b + expected g i S (kind s b) =
        C.apgProfile cap (C.welfare (law T)) s b + expected g i T (kind s b)
  accused : ∃ s b, kind s b = some false

variable (H : Schedules C cap law g i top kind)
include H

theorem stronger_at_cap (hS : ∀ r, S r ∈ Set.Icc 0 top) (hj : C.JustifiedAPG cap (law S)) {a b : R} (ha : i a < g a)
    (hb : i b < g b) (hlr : g a * i b < g b * i a) (hpos : 0 < S a) : S b = top := by
  by_contra hne
  obtain ⟨T, hT, h1, h2, h3⟩ := shift_exists ha hb hlr hS hpos (lt_of_le_of_ne (hS b).2 hne)
  refine hj.2 _ (H.feasible T hT) (superiorP_of_le (fun s x => ?_) ?_)
  · have e := H.alike T S hT hS h1 s x
    rcases hk : kind s x with _ | _ | _ <;> rw [hk] at e <;> simp only [expected] at e <;> linarith
  · obtain ⟨s, x, hk⟩ := H.accused
    have e := H.alike T S hT hS h1 s x
    rw [hk] at e
    simp only [expected] at e
    exact ⟨s, x, by linarith⟩

end InContract

section Lot

variable {p t D H k x : ℝ}

theorem lot_total_iff (ht : 0 < t) :
    (1 - p) * x + p * (x - H) + p * x ≤ (1 - p) * (x - t * (D + k)) + p * (x - (1 - t) * H) + p * (x - t * k) ↔
      (1 - p) * D + k ≤ p * H := by
  have e : (1 - p) * (x - t * (D + k)) + p * (x - (1 - t) * H) + p * (x - t * k) -
      ((1 - p) * x + p * (x - H) + p * x) = t * (p * H - ((1 - p) * D + k)) := by ring
  rw [← sub_nonneg, e, mul_nonneg_iff_of_pos_left ht, sub_nonneg]

theorem lot_refused (ht : 0 < t) (h : p * H < (1 - p) * D + k) :
    ¬ ∀ φ, Chooser φ → (1 - p) * φ x + p * φ (x - H) + p * φ x ≤
      (1 - p) * φ (x - t * (D + k)) + p * φ (x - (1 - t) * H) + p * φ (x - t * k) := fun K =>
  absurd ((lot_total_iff ht).1 (K id chooser_id)) (not_le.2 h)

end Lot

section Compensation

variable {p H G b r l : ℝ}

theorem compensation_total_iff : 0 ≤ p * (H - G) - (1 - p) * (b + l * r) ↔ (1 - p) * (b + l * r) ≤ p * (H - G) :=
    sub_nonneg

theorem compensation_no_help (hp : p ≤ 1) (hr : 0 ≤ r) (hl : 1 ≤ l) (h : p * (H - G) < (1 - p) * (b + r)) :
    p * (H - G) - (1 - p) * (b + l * r) < 0 := by
  have : (1 - p) * (b + r) ≤ (1 - p) * (b + l * r) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right hl hr]) (by linarith)
  linarith

end Compensation

section Privilege

variable {ι : Type*} {J : Finset ι} {v y l : ι → ℝ} {m b L k : ℝ}

theorem yield_superior (hm : 0 < m) (hL : 0 < L) :
    (∀ φ, Chooser φ → m * φ (b - L) ≤ m * φ b) ∧ ∃ φ, Chooser φ ∧ m * φ (b - L) < m * φ b :=
  ⟨fun _ hφ => mul_le_mul_of_nonneg_left (hφ.1 (by linarith)) hm.le,
    id, chooser_id, mul_lt_mul_of_pos_left (by show b - L < b; linarith) hm⟩

theorem secrecy_refused (hm : 0 < m) (hl : ∀ j ∈ J, 0 ≤ l j) (h1 : b - L < k) (h2 : k ≤ b)
    (h3 : ∀ j ∈ J, k ≤ y j - l j) :
    ¬ ∀ φ, Chooser φ → m * φ b + ∑ j ∈ J, v j * φ (y j - l j) ≤ m * φ (b - L) + ∑ j ∈ J, v j * φ (y j) := by
  intro K
  have h := K _ (chooser_min k)
  rw [min_eq_right h2, min_eq_left h1.le] at h
  have e : ∑ j ∈ J, v j * min (y j - l j) k = ∑ j ∈ J, v j * min (y j) k := sum_congr rfl fun j hj => by
    rw [min_eq_right (h3 j hj), min_eq_right (by linarith [h3 j hj, hl j hj])]
  rw [e] at h
  have := mul_lt_mul_of_pos_left h1 hm
  linarith

end Privilege

section Report

variable {S q d r : ℝ}

theorem report_pays_iff (hd : d < 1) : d * S + (1 - d) * r ≤ q * S ↔ r ≤ S * (q - d) / (1 - d) := by
  rw [le_div_iff₀ (sub_pos.2 hd)]
  constructor <;> intro h <;> linarith

theorem whole_chance_defeats (hS : 0 < S) (hq : q < 1) (hd : 0 < d) : q * S < d * S + (1 - d) * (q * S) := by
  have := mul_pos (mul_pos hd hS) (sub_pos.2 hq)
  linarith

end Report

theorem early_iff {p x s c H : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hc : 0 ≤ c) (hH : 0 ≤ H) (high : x ≤ s) :
    (∀ φ, Chooser φ → φ s + (1 - p) * φ x + p * φ (x - H) ≤ φ (s - c) + φ x) ↔ c ≤ p * H := by
  rw [← PaidInstead.share_iff h0 h1 hc hH high]
  refine forall₂_congr fun φ _ => ?_
  constructor <;> intro K <;> linarith

noncomputable def exG : Fin 2 → ℝ := ![3 / 10, 6 / 10]

noncomputable def exI : Fin 2 → ℝ := ![2 / 10, 1 / 10]

example : ∑ r, (![0, 12] : Fin 2 → ℝ) r * (exG r - exI r) = ∑ r, (![10, 10] : Fin 2 → ℝ) r * (exG r - exI r) ∧
    ∑ r, (![0, 12] : Fin 2 → ℝ) r * exI r = 6 / 5 ∧ ∑ r, (![10, 10] : Fin 2 → ℝ) r * exI r = 3 ∧
    ∑ r, (![0, 12] : Fin 2 → ℝ) r * exG r = 36 / 5 ∧ ∑ r, (![10, 10] : Fin 2 → ℝ) r * exG r = 9 := by
  simp only [Fin.sum_univ_two, exG, exI, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

example : ∑ r, move exG exI (![10, 10] : Fin 2 → ℝ) 0 1 1 r * exI r < ∑ r, (![10, 10] : Fin 2 → ℝ) r * exI r :=
  (shift_dominates one_pos (by norm_num [exG, exI]) (by norm_num [exG, exI]) (by norm_num [exG, exI])).2.1

example (T : Fin 2 → ℝ) (hT : ∀ r, T r ∈ Set.Icc (0 : ℝ) 12)
    (hd : ∑ r, (![0, 12] : Fin 2 → ℝ) r * (exG r - exI r) ≤ ∑ r, T r * (exG r - exI r)) :
    ∑ r, (![0, 12] : Fin 2 → ℝ) r * exI r ≤ ∑ r, T r * exI r :=
  (threshold_best (m := 2) (by norm_num) hT
    (fun r => by fin_cases r <;> norm_num [exG, exI]) (fun r => by fin_cases r <;> norm_num [exG, exI]) hd).1

noncomputable def clip (S : Fin 2 → ℝ) (r : Fin 2) : ℝ := max 0 (min (S r) 12)

theorem clip_eq {S : Fin 2 → ℝ} (h : ∀ r, S r ∈ Set.Icc (0 : ℝ) 12) : clip S = S := by
  funext r; unfold clip; rw [min_eq_left (h r).2, max_eq_right (h r).1]

noncomputable def exLaw (S : Fin 2 → ℝ) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then 20 - ∑ r, clip S r * exG r else if b = 1 then 20 - ∑ r, clip S r * exI r
    else if b = 2 then 2 + ∑ r, clip S r * (exG r - exI r) else 20

theorem exSchedules : Schedules (SmallTable.mk exLaw) (fun _ => False) (fun S => S) exG exI 12
    (fun _ (b : Fin 5) => if b = 0 then some true else if b = 1 then some false else none) := by
  refine ⟨fun _ _ => Set.mem_univ _, fun S T hS hT h s b => ?_, ⟨(0 : Fin 3), (1 : Fin 5), rfl⟩⟩
  rw [CoreOD.apgProfile_bot, CoreOD.apgProfile_bot]
  show exLaw S s b + _ = exLaw T s b + _
  unfold exLaw
  rw [clip_eq hS, clip_eq hT]
  by_cases h0 : b = (0 : Fin 5)
  · simp only [ite_eq_left h0, expected]; ring
  by_cases h1 : b = (1 : Fin 5)
  · simp only [ite_eq_right h0, ite_eq_left h1, expected]; ring
  · simp only [ite_eq_right h0, ite_eq_right h1, expected, h]

example : ¬ (SmallTable.mk exLaw).JustifiedAPG (fun _ => False) (![10, 10] : Fin 2 → ℝ) := fun hj => by
  have h := stronger_at_cap exSchedules (S := ![10, 10]) (fun r => by fin_cases r <;> norm_num) hj (a := 0) (b := 1)
    (by norm_num [exG, exI]) (by norm_num [exG, exI]) (by norm_num [exG, exI]) (by norm_num)
  norm_num at h

example : (¬ ∀ φ, Chooser φ → (1 - 1 / 5) * φ 0 + 1 / 5 * φ (0 - 10) + 1 / 5 * φ 0 ≤
      (1 - 1 / 5) * φ (0 - 1 / 4 * (3 + 0)) + 1 / 5 * φ (0 - (1 - 1 / 4) * 10) + 1 / 5 * φ (0 - 1 / 4 * 0)) ∧
    ¬ ∀ φ, Chooser φ → (1 - 3 / 13) * φ 0 + 3 / 13 * φ (0 - 10) + 3 / 13 * φ 0 ≤
      (1 - 3 / 13) * φ (0 - 1 / 4 * (3 + 1 / 10)) + 3 / 13 * φ (0 - (1 - 1 / 4) * 10) +
        3 / 13 * φ (0 - 1 / 4 * (1 / 10)) :=
  ⟨lot_refused (by norm_num) (by norm_num), lot_refused (by norm_num) (by norm_num)⟩

example : (1 / 5 : ℝ) * (6 - 0) - (1 - 1 / 5) * (1 + 1 * 3) < 0 :=
  compensation_no_help (by norm_num) (by norm_num) le_rfl (by norm_num)

example : ¬ ∀ φ, Chooser φ → 1 * φ 0 + ∑ _j : Fin 3, 1 * φ (0 - 4) ≤ 1 * φ (0 - 10) + ∑ _j : Fin 3, 1 * φ 0 :=
  secrecy_refused (J := univ) (v := fun _ => 1) (y := fun _ => 0) (l := fun _ => 4) (k := -4) one_pos
    (fun _ _ => by norm_num) (by norm_num) (by norm_num) fun _ _ => by norm_num

example : 1 / 8 * 400 + (1 - 1 / 8) * (1 / 4 * 400) = (275 / 2 : ℝ) ∧ (1 / 4 * 400 : ℝ) = 100 ∧
    1 / 8 * 400 + (1 - 1 / 8) * (400 / 7) ≤ (1 / 4 * 400 : ℝ) :=
  ⟨by norm_num, by norm_num, (report_pays_iff (by norm_num)).2 (by norm_num)⟩

example : ∀ φ, Chooser φ → φ 5 + (1 - 1 / 4) * φ 0 + 1 / 4 * φ (0 - 10) ≤ φ (5 - 2) + φ 0 :=
  (early_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

theorem exLaw_justified : (SmallTable.mk exLaw).JustifiedAPG (fun _ => False) (![12, 12] : Fin 2 → ℝ) := by
  refine ⟨Set.mem_univ _, fun T _ hsup => ?_⟩
  obtain ⟨hp, φ₀, -, h₀⟩ := hsup
  change PrefersP _ (Contract.apgProfile _ _ _) (Contract.apgProfile _ _ _) at hp
  rw [CoreOD.apgProfile_bot, CoreOD.apgProfile_bot] at hp
  have hc : ∀ r, clip T r ∈ Set.Icc (0 : ℝ) 12 := fun r => ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  obtain ⟨n, hn⟩ := hp.exists
  have h := hn _ (chooser_min (46 / 5))
  rw [SmallTable.valueP_eq, SmallTable.valueP_eq] at h
  have e12 : clip ![12, 12] = ![12, 12] := clip_eq fun r => by fin_cases r <;> norm_num
  have hS : ∀ (s : Fin 3) (b : Fin 5), min (exLaw ![12, 12] s b) (46 / 5) = 46 / 5 := fun s b => by
    refine min_eq_right ?_
    unfold exLaw
    rw [e12]
    split_ifs <;> norm_num [Fin.sum_univ_two, exG, exI]
  have h2 : 46 / 5 ≤ exLaw T 0 2 := by
    by_contra hlt
    refine absurd h (not_le.2 ?_)
    refine sum_lt_sum (fun s _ => sum_le_sum fun b _ => ?_) ⟨(0 : Fin 3), mem_univ _, sum_lt_sum (fun b _ => ?_)
      ⟨(2 : Fin 5), mem_univ _, ?_⟩⟩
    · exact (min_le_right _ _).trans (hS s b).ge
    · exact (min_le_right _ _).trans (hS 0 b).ge
    · exact ((min_le_left _ _).trans_lt (not_le.1 hlt)).trans_le (hS 0 2).ge
  have h3 : exLaw T 0 2 = 2 + (clip T 0 * (1 / 10) + clip T 1 * (5 / 10)) := by
    unfold exLaw
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    simp only [Fin.sum_univ_two, exG, exI, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have a0 := (hc 0).2
  have a1 := (hc 1).2
  have hT : clip T = clip ![12, 12] := by
    rw [e12]; funext r; fin_cases r
    · show clip T 0 = 12; linarith
    · show clip T 1 = 12; linarith
  have eq : exLaw T = exLaw ![12, 12] := by unfold exLaw; rw [hT]
  obtain ⟨m, hm⟩ := h₀.exists
  change valueP _ _ _ (Contract.apgProfile _ _ _) < valueP _ _ _ (Contract.apgProfile _ _ _) at hm
  rw [CoreOD.apgProfile_bot, CoreOD.apgProfile_bot, SmallTable.valueP_eq, SmallTable.valueP_eq] at hm
  refine absurd hm (not_lt.2 (le_of_eq ?_))
  show ∑ s : Fin 3, ∑ b : Fin 5, φ₀ (exLaw T s b) = ∑ s : Fin 3, ∑ b : Fin 5, φ₀ (exLaw ![12, 12] s b)
  rw [eq]

example : (![12, 12] : Fin 2 → ℝ) 1 = 12 :=
  stronger_at_cap exSchedules (S := ![12, 12]) (fun r => by fin_cases r <;> norm_num) exLaw_justified (a := 0) (b := 1)
    (by norm_num [exG, exI]) (by norm_num [exG, exI]) (by norm_num [exG, exI]) (by norm_num)

example : ∑ r, Function.update (![10, 10] : Fin 2 → ℝ) 0 0 r * exI r < ∑ r, (![10, 10] : Fin 2 → ℝ) r * exI r :=
  (blunt_off (g := ![1 / 10, 6 / 10]) (i := exI) (S := ![10, 10]) (a := 0) (by norm_num [exI]) (by norm_num)
    (by norm_num [exI])
    (by norm_num)).2.1

example : (0 : ℝ) ≤ 1 / 2 * (4 - 0) - (1 - 1 / 2) * (1 + 1 * 3) := compensation_total_iff.2 (by norm_num)

example : ∀ φ, Chooser φ → 1 * φ (0 - 10) ≤ 1 * φ 0 := (yield_superior one_pos (by norm_num)).1

example : (1 / 4 * 400 : ℝ) < 1 / 8 * 400 + (1 - 1 / 8) * (1 / 4 * 400) :=
  whole_chance_defeats (by norm_num) (by norm_num) (by norm_num)

end Lex.StrongerEvidence
