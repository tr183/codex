import Lex.Defences
import Lex.OrderInForce
import Lex.OrderOnForce

namespace Lex.ForceOnTheEvidence

open Finset FiniteLots Contract ForceFormula OrderOnForce MinCascade

section OneCase

variable {A f h u q : ℝ}

def worth (A f h u q : ℝ) : ℝ := q * A - ((1 - q) * h + q * u * f)

theorem enough_iff (hh : 0 ≤ h) (hu : u * f < A) : 0 ≤ worth A f h u q ↔ Defences.handBelief h (A - u * f) ≤ q := by
  rw [← Defences.warranted_iff hh (sub_pos.2 hu)]
  unfold worth
  constructor <;> intro h <;> linarith

theorem more_iff (hh : 0 ≤ h) (hu : u * f < A) : 0 < worth A f h u q ↔ Defences.handBelief h (A - u * f) < q := by
  unfold Defences.handBelief worth
  rw [div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

theorem never (hh : 0 < h) (hf : 0 < f) (hu : A / f < u) (h0 : 0 ≤ q) (h1 : q ≤ 1) : worth A f h u q < 0 := by
  have hu' : A < u * f := (div_lt_iff₀ hf).1 hu
  unfold worth
  rcases h0.eq_or_lt with rfl | h0
  · linarith
  · have := mul_lt_mul_of_pos_left hu' h0
    linarith [mul_nonneg (sub_nonneg.2 h1) hh.le]

theorem shot_never (h0 : 0 ≤ q) (h1 : q ≤ 1) : (1 / 2283 ≤ u → worth (1 / 10000) shot shot u q < 0) ∧ (1 / 114 ≤ u → worth (1 / 500) shot shot u q < 0) ∧
    (1 / 7 ≤ u → worth (561 / 17791) shot shot u q < 0) ∧ (1 / 6 ≤ u → worth (35 / 1000) shot shot u q < 0) ∧ (1 / 4 ≤ u → worth (16 / 300) shot shot u q < 0) := by
  have hs : (0 : ℝ) < shot := by norm_num [shot]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact never hs hs (lt_of_lt_of_le (by norm_num [shot]) h) h0 h1

theorem beliefs : (∀ x ∈ ({(561 / 17791, 0, 87), (561 / 17791, 1 / 20, 91), (561 / 17791, 1 / 10, 96)} : Set (ℝ × ℝ × ℝ)), x.2.2 / 100 < Defences.handBelief shot (x.1 - x.2.1 * shot) ∧ Defences.handBelief shot (x.1 - x.2.1 * shot) < (x.2.2 + 1) / 100) ∧
    (∀ x ∈ ({(35 / 1000, 0, 86), (35 / 1000, 1 / 20, 90), (35 / 1000, 1 / 10, 94)} : Set (ℝ × ℝ × ℝ)), x.2.2 / 100 < Defences.handBelief shot (x.1 - x.2.1 * shot) ∧ Defences.handBelief shot (x.1 - x.2.1 * shot) < (x.2.2 + 1) / 100) ∧
    (∀ x ∈ ({(16 / 300, 0, 81), (16 / 300, 1 / 20, 84), (16 / 300, 1 / 10, 88)} : Set (ℝ × ℝ × ℝ)), x.2.2 / 100 < Defences.handBelief shot (x.1 - x.2.1 * shot) ∧ Defences.handBelief shot (x.1 - x.2.1 * shot) < (x.2.2 + 1) / 100) := by
  unfold Defences.handBelief
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx <;> rcases hx with rfl | rfl | rfl <;> norm_num [shot]

theorem bystander_more_iff {r b : ℝ} (hh : 0 ≤ h) (hu : u * f < A) : 0 < worth A f h u q - r * b ↔ (h + r * b) / (h + (A - u * f)) < q := by
  unfold worth
  rw [div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

theorem bystander_iff {r b : ℝ} (hh : 0 ≤ h) (hu : u * f < A) : 0 ≤ worth A f h u q - r * b ↔ (h + r * b) / (h + (A - u * f)) ≤ q := by
  unfold worth
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

theorem two_shares : 14 / 1000 < worth (561 / 17791) shot shot (1 / 50) (95 / 100) ∧ worth (561 / 17791) shot shot (1 / 3) (95 / 100) < -(53 / 1000) := by
  unfold worth
  constructor <;> norm_num [shot]

end OneCase

structure Account (ι : Type*) where
  w : ι → ℝ
  q : ι → ℝ
  A : ι → ℝ
  f : ι → ℝ
  h : ι → ℝ
  u : ι → ℝ
  r : ι → ℝ
  b : ι → ℝ

namespace Account

variable {ι : Type*} [DecidableEq ι] (D : Account ι)

def net (i : ι) : ℝ := worth (D.A i) (D.f i) (D.h i) (D.u i) (D.q i) - D.r i * D.b i

def wt (p : ι × Fin 4) : ℝ := D.w p.1 * (![D.q p.1, 1 - D.q p.1, D.q p.1 * D.u p.1, D.r p.1] : Fin 4 → ℝ) p.2

def lv (y : ℝ) (S : Finset ι) (p : ι × Fin 4) : ℝ :=
  if p.1 ∈ S then (![y, y - D.h p.1, y - D.f p.1, y - D.b p.1] : Fin 4 → ℝ) p.2 else (![y - D.A p.1, y, y, y] : Fin 4 → ℝ) p.2

def total (I : Finset ι) (y : ℝ) (S : Finset ι) : ℝ := ∑ p ∈ I ×ˢ (univ : Finset (Fin 4)), D.wt p * D.lv y S p

def Fits (I E : Finset ι) : Prop := ∀ i ∈ I, (0 < D.net i → i ∈ E) ∧ (i ∈ E → 0 ≤ D.net i)

def gain (I S : Finset ι) : ℝ := ∑ i ∈ I, if i ∈ S then D.w i * D.net i else 0

def Helps (I : Finset ι) : Prop := ∃ i ∈ I, 0 < D.w i ∧ 0 < D.net i

omit [DecidableEq ι] in
open Classical in

theorem fits_more (I : Finset ι) : D.Fits I (I.filter fun i => 0 < D.net i) ∧ D.Fits I (I.filter fun i => 0 ≤ D.net i) :=
  ⟨fun _ hi => ⟨fun h => mem_filter.2 ⟨hi, h⟩, fun h => (mem_filter.1 h).2.le⟩, fun _ hi => ⟨fun h => mem_filter.2 ⟨hi, h.le⟩, fun h => (mem_filter.1 h).2⟩⟩

variable {D} {I E S : Finset ι} {y : ℝ}

theorem Fits.term (hE : D.Fits I E) (hw : ∀ i ∈ I, 0 ≤ D.w i) {i : ι} (hi : i ∈ I) : (if i ∈ S then D.w i * D.net i else 0) ≤ if i ∈ E then D.w i * D.net i else 0 := by
  by_cases h1 : i ∈ E
  · rw [ite_eq_left h1]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hw i hi) ((hE i hi).2 h1)
  · rw [ite_eq_right h1]
    split_ifs
    · exact mul_nonpos_of_nonneg_of_nonpos (hw i hi) (not_lt.1 fun h2 => h1 ((hE i hi).1 h2))
    · exact le_rfl

variable (D) in
theorem sum_classes (φ : ℝ → ℝ) (I S : Finset ι) (y : ℝ) : ∑ p ∈ I ×ˢ (univ : Finset (Fin 4)), D.wt p * φ (D.lv y S p) =
    ∑ i ∈ I, D.w i * (if i ∈ S then D.q i * φ y + (1 - D.q i) * φ (y - D.h i) + D.q i * D.u i * φ (y - D.f i) + D.r i * φ (y - D.b i) else D.q i * φ (y - D.A i) + (1 - D.q i) * φ y + D.q i * D.u i * φ y + D.r i * φ y) := by
  rw [sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_four]
  unfold wt lv
  split_ifs <;> simp <;> ring

theorem total_eq : D.total I y S = D.total I y ∅ + D.gain I S := by
  unfold total gain
  refine (D.sum_classes id I S y).trans ?_
  rw [show ∑ p ∈ I ×ˢ (univ : Finset (Fin 4)), D.wt p * D.lv y ∅ p = _ from D.sum_classes id I ∅ y, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [ite_eq_right (notMem_empty i)]
  unfold net worth
  split_ifs <;> simp only [id] <;> ring

theorem best (hE : D.Fits I E) (hw : ∀ i ∈ I, 0 ≤ D.w i) (S : Finset ι) : D.total I y S ≤ D.total I y E := by
  rw [total_eq, total_eq (S := E)]
  exact add_le_add_right (sum_le_sum fun i hi => hE.term hw hi) _

theorem best_strict (hE : D.Fits I E) (hw : ∀ i ∈ I, 0 ≤ D.w i) {i : ι} (hi : i ∈ I) (hwi : 0 < D.w i) (hd : (0 < D.net i ∧ i ∉ S) ∨ (D.net i < 0 ∧ i ∈ S)) :
    D.total I y S < D.total I y E := by
  rw [total_eq, total_eq (S := E)]
  refine add_lt_add_right (sum_lt_sum (fun j hj => hE.term hw hj) ⟨i, hi, ?_⟩) _
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left ((hE i hi).1 h1), ite_eq_right h2]
    exact mul_pos hwi h1
  · rw [ite_eq_right fun h3 => absurd ((hE i hi).2 h3) (not_le.2 h1), ite_eq_left h2]
    exact mul_neg_of_pos_of_neg hwi h1

theorem Fits.beats_ban (hE : D.Fits I E) (hw : ∀ i ∈ I, 0 ≤ D.w i) (hs : D.Helps I) : D.total I y ∅ < D.total I y E := by
  obtain ⟨i, hi, hwi, hb⟩ := hs
  exact best_strict hE hw hi hwi (Or.inl ⟨hb, notMem_empty i⟩)

theorem gain_iff : 0 ≤ D.gain I E ↔ D.total I y ∅ ≤ D.total I y E := by rw [total_eq (S := E), le_add_iff_nonneg_right]

theorem gain_pos_iff : 0 < D.gain I E ↔ D.total I y ∅ < D.total I y E := by rw [total_eq (S := E), lt_add_iff_pos_right]

theorem Fits.gain_nonneg (hE : D.Fits I E) (hw : ∀ i ∈ I, 0 ≤ D.w i) : 0 ≤ D.gain I E := (gain_iff (y := 0)).2 (best hE hw ∅)

theorem Fits.gain_pos (hE : D.Fits I E) (hw : ∀ i ∈ I, 0 ≤ D.w i) (hs : D.Helps I) : 0 < D.gain I E := (gain_pos_iff (y := 0)).2 (hE.beats_ban hw hs)

theorem deeper {φ : ℝ → ℝ} (hφ : Chooser φ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : b * (φ y - φ (y - a)) ≤ a * (φ y - φ (y - b)) := by
  have hb := ha.trans_le hab
  have := (trade_weak ha hb (show y - b < y by linarith) (show y - a < y by linarith)).2 ⟨by linarith, by rw [min_self, sub_sub_cancel, sub_sub_cancel, mul_comm]⟩ φ hφ
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  linarith

theorem over_wider_of (hE : ∀ i ∈ I, 0 < D.net i → i ∈ E) (hS : ∀ i ∈ I, i ∈ E → i ∈ S) (hw : ∀ i ∈ I, 0 ≤ D.w i) (hq : ∀ i ∈ I, 0 ≤ D.q i ∧ D.q i ≤ 1) (hu : ∀ i ∈ I, 0 ≤ D.u i) (hr : ∀ i ∈ I, 0 ≤ D.r i)
    (hA : ∀ i ∈ I, 0 < D.A i) (hf : ∀ i ∈ I, D.A i ≤ D.f i) (hh : ∀ i ∈ I, D.A i ≤ D.h i) (hb : ∀ i ∈ I, D.A i ≤ D.b i) :
    Weak (I ×ˢ (univ : Finset (Fin 4))) D.wt (D.lv y E) (D.lv y S) := fun φ hφ => by
  rw [D.sum_classes, D.sum_classes]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
  by_cases h1 : i ∈ E
  · rw [ite_eq_left h1, ite_eq_left (hS i hi h1)]
  · rw [ite_eq_right h1]
    split_ifs with h0
    · have h2 : D.net i ≤ 0 := not_lt.1 fun h2 => h1 (hE i hi h2)
      unfold net worth at h2
      have d1 := mul_le_mul_of_nonneg_left (deeper (y := y) hφ (hA i hi) (hh i hi)) (sub_nonneg.2 (hq i hi).2)
      have d2 := mul_le_mul_of_nonneg_left (deeper (y := y) hφ (hA i hi) (hf i hi)) (mul_nonneg (hq i hi).1 (hu i hi))
      have d5 := mul_le_mul_of_nonneg_left (deeper (y := y) hφ (hA i hi) (hb i hi)) (hr i hi)
      have d0 : 0 ≤ φ y - φ (y - D.A i) := sub_nonneg.2 (hφ.1 (by linarith [hA i hi]))
      have d3 : D.A i * (D.q i * (φ y - φ (y - D.A i))) ≤ D.A i * ((1 - D.q i) * (φ y - φ (y - D.h i)) + D.q i * D.u i * (φ y - φ (y - D.f i)) + D.r i * (φ y - φ (y - D.b i))) := by
        have d4 := mul_le_mul_of_nonneg_right h2 d0
        linarith
      linarith [le_of_mul_le_mul_left d3 (hA i hi)]
    · exact le_rfl

theorem over_wider (hE : D.Fits I E) (hS : ∀ i ∈ I, i ∈ E → i ∈ S) (hw : ∀ i ∈ I, 0 ≤ D.w i) (hq : ∀ i ∈ I, 0 ≤ D.q i ∧ D.q i ≤ 1) (hu : ∀ i ∈ I, 0 ≤ D.u i) (hr : ∀ i ∈ I, 0 ≤ D.r i)
    (hA : ∀ i ∈ I, 0 < D.A i) (hf : ∀ i ∈ I, D.A i ≤ D.f i) (hh : ∀ i ∈ I, D.A i ≤ D.h i) (hb : ∀ i ∈ I, D.A i ≤ D.b i) :
    Weak (I ×ˢ (univ : Finset (Fin 4))) D.wt (D.lv y E) (D.lv y S) := over_wider_of (fun i hi => (hE i hi).1) hS hw hq hu hr hA hf hh hb

theorem over_permission (hE : D.Fits I E) (hw : ∀ i ∈ I, 0 ≤ D.w i) (hq : ∀ i ∈ I, 0 ≤ D.q i ∧ D.q i ≤ 1) (hu : ∀ i ∈ I, 0 ≤ D.u i) (hr : ∀ i ∈ I, 0 ≤ D.r i)
    (hA : ∀ i ∈ I, 0 < D.A i) (hf : ∀ i ∈ I, D.A i ≤ D.f i) (hh : ∀ i ∈ I, D.A i ≤ D.h i) (hb : ∀ i ∈ I, D.A i ≤ D.b i) :
    Weak (I ×ˢ (univ : Finset (Fin 4))) D.wt (D.lv y E) (D.lv y I) := over_wider hE (fun _ hi _ => hi) hw hq hu hr hA hf hh hb

theorem over_narrower (hE : D.Fits I E) (hS : ∀ i ∈ I, i ∈ S → i ∈ E) (hw : ∀ i ∈ I, 0 ≤ D.w i) (hq : ∀ i ∈ I, 0 ≤ D.q i ∧ D.q i ≤ 1) (hu : ∀ i ∈ I, 0 ≤ D.u i) (hr : ∀ i ∈ I, 0 ≤ D.r i)
    (hf0 : ∀ i ∈ I, 0 < D.f i) (hh0 : ∀ i ∈ I, 0 < D.h i) (hb0 : ∀ i ∈ I, 0 < D.b i) (hf : ∀ i ∈ I, D.f i ≤ D.A i) (hh : ∀ i ∈ I, D.h i ≤ D.A i) (hb : ∀ i ∈ I, D.b i ≤ D.A i) :
    Weak (I ×ˢ (univ : Finset (Fin 4))) D.wt (D.lv y E) (D.lv y S) := fun φ hφ => by
  rw [D.sum_classes, D.sum_classes]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
  have hA := (hf0 i hi).trans_le (hf i hi)
  by_cases h1 : i ∈ E
  · rw [ite_eq_left h1]
    split_ifs with h0
    · exact le_rfl
    · have h2 := (hE i hi).2 h1
      unfold net worth at h2
      have d1 := mul_le_mul_of_nonneg_left (deeper (y := y) hφ (hh0 i hi) (hh i hi)) (sub_nonneg.2 (hq i hi).2)
      have d2 := mul_le_mul_of_nonneg_left (deeper (y := y) hφ (hf0 i hi) (hf i hi)) (mul_nonneg (hq i hi).1 (hu i hi))
      have d5 := mul_le_mul_of_nonneg_left (deeper (y := y) hφ (hb0 i hi) (hb i hi)) (hr i hi)
      have d0 : 0 ≤ φ y - φ (y - D.A i) := sub_nonneg.2 (hφ.1 (by linarith))
      have d3 : D.A i * ((1 - D.q i) * (φ y - φ (y - D.h i)) + D.q i * D.u i * (φ y - φ (y - D.f i)) + D.r i * (φ y - φ (y - D.b i))) ≤ D.A i * (D.q i * (φ y - φ (y - D.A i))) := by
        have d4 := mul_le_mul_of_nonneg_right h2 d0
        linarith
      linarith [le_of_mul_le_mul_left d3 hA]
  · rw [ite_eq_right h1, ite_eq_right fun h0 => h1 (hS i hi h0)]

theorem over_ban (hE : D.Fits I E) (hw : ∀ i ∈ I, 0 ≤ D.w i) (hq : ∀ i ∈ I, 0 ≤ D.q i ∧ D.q i ≤ 1) (hu : ∀ i ∈ I, 0 ≤ D.u i) (hr : ∀ i ∈ I, 0 ≤ D.r i)
    (hf0 : ∀ i ∈ I, 0 < D.f i) (hh0 : ∀ i ∈ I, 0 < D.h i) (hb0 : ∀ i ∈ I, 0 < D.b i) (hf : ∀ i ∈ I, D.f i ≤ D.A i) (hh : ∀ i ∈ I, D.h i ≤ D.A i) (hb : ∀ i ∈ I, D.b i ≤ D.A i) :
    Weak (I ×ˢ (univ : Finset (Fin 4))) D.wt (D.lv y E) (D.lv y ∅) := over_narrower hE (fun _ _ h => absurd h (notMem_empty _)) hw hq hu hr hf0 hh0 hb0 hf hh hb

variable (D) in

def withShare (u : ι → ℝ) : Account ι := { D with u := u }

omit [DecidableEq ι] in
theorem net_anti {u v : ι → ℝ} {i : ι} (hq : 0 ≤ D.q i) (hf : 0 ≤ D.f i) (h : u i ≤ v i) : (D.withShare v).net i ≤ (D.withShare u).net i := by
  have := mul_le_mul_of_nonneg_left h (mul_nonneg hq hf)
  show worth _ _ _ (v i) _ - _ ≤ worth _ _ _ (u i) _ - _
  unfold worth
  simp only [withShare]
  linarith

omit [DecidableEq ι] in

theorem no_common_law {u v : ι → ℝ} {i : ι} (hi : i ∈ I) (h1 : 0 < (D.withShare u).net i) (h2 : (D.withShare v).net i < 0) : ¬ ((D.withShare u).Fits I E ∧ (D.withShare v).Fits I E) :=
  fun h => absurd ((h.2 i hi).2 ((h.1 i hi).1 h1)) (not_le.2 h2)

theorem highest_share {u v : ι → ℝ} (hE : (D.withShare v).Fits I E) (hw : ∀ i ∈ I, 0 ≤ D.w i) (hq : ∀ i ∈ I, 0 ≤ D.q i) (hf : ∀ i ∈ I, 0 ≤ D.f i) (h : ∀ i ∈ I, u i ≤ v i) :
    0 ≤ (D.withShare u).gain I E ∧ ((D.withShare v).Helps I → 0 < (D.withShare u).gain I E) := by
  have key : (D.withShare v).gain I E ≤ (D.withShare u).gain I E := sum_le_sum fun i hi => by
    split_ifs
    · exact mul_le_mul_of_nonneg_left (net_anti (hq i hi) (hf i hi) (h i hi)) (hw i hi)
    · exact le_rfl
  exact ⟨(hE.gain_nonneg hw).trans key, fun hs => (hE.gain_pos hw hs).trans_le key⟩

theorem against_permission : D.total I y I ≤ D.total I y E ↔ ∑ i ∈ I with i ∉ E, D.w i * D.net i ≤ 0 := by
  have h1 : D.gain I I = D.gain I E + ∑ i ∈ I with i ∉ E, D.w i * D.net i := by
    unfold gain
    rw [sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => by by_cases h : i ∈ E <;> simp [h, hi]
  rw [total_eq (S := I), total_eq (S := E), h1]
  constructor <;> intro h <;> linarith

omit [DecidableEq ι] in

theorem near_iff {i : ι} (h : 0 < D.q i * D.f i) : D.net i ≤ 0 ↔ (D.q i * D.A i - (1 - D.q i) * D.h i - D.r i * D.b i) / (D.q i * D.f i) ≤ D.u i := by
  unfold net worth
  rw [div_le_iff₀ h]
  constructor <;> intro h <;> linarith

theorem trusted_iff {P : Finset ι} (hP : P ⊆ I) : D.total I y ∅ ≤ D.total I y P ↔ 0 ≤ ∑ i ∈ P, D.w i * D.net i := by
  rw [← gain_iff, gain, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hP]

theorem overtrusted {P : Finset ι} (hP : P ⊆ I) (hw : ∀ i ∈ I, 0 ≤ D.w i) (hb : ∀ i ∈ P, D.net i < 0) {i : ι} (hi : i ∈ P) (hwi : 0 < D.w i) : D.total I y P < D.total I y ∅ :=
  not_le.1 fun h => absurd ((trusted_iff hP).1 h) (not_le.2 (sum_neg' (fun j hj => mul_nonpos_of_nonneg_of_nonpos (hw j (hP hj)) (hb j hj).le) ⟨i, hi, mul_neg_of_pos_of_neg hwi (hb i hi)⟩))

theorem pretext_iff (hE : E ⊆ I) {z : ℝ} : D.total I y ∅ ≤ D.total I y E - z ↔ z ≤ ∑ i ∈ E, D.w i * D.net i := by
  rw [total_eq (S := E), gain, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hE]
  constructor <;> intro h <;> linarith

omit [DecidableEq ι] in

theorem fits_empty (hE : D.Fits I E) (hE' : E ⊆ I) (hq : ∀ i ∈ I, 0 ≤ D.q i ∧ D.q i ≤ 1) (hh : ∀ i ∈ I, 0 < D.h i) (hf : ∀ i ∈ I, 0 < D.f i) (hu : ∀ i ∈ I, D.A i / D.f i < D.u i) (hrb : ∀ i ∈ I, 0 ≤ D.r i * D.b i) : E = ∅ :=
  eq_empty_of_forall_notMem fun i hi => absurd ((hE i (hE' hi)).2 hi) (not_le.2 (by
    have := never (hh i (hE' hi)) (hf i (hE' hi)) (hu i (hE' hi)) (hq i (hE' hi)).1 (hq i (hE' hi)).2
    unfold net
    linarith [hrb i (hE' hi)]))

variable (D) in

def scale (c : ℝ) : Account ι := { D with A := fun i => c * D.A i, f := fun i => c * D.f i, h := fun i => c * D.h i, b := fun i => c * D.b i }

theorem scale_lv (c : ℝ) (p : ι × Fin 4) : (D.scale c).lv 0 S p = c * D.lv 0 S p := by
  obtain ⟨i, j⟩ := p
  unfold lv scale
  fin_cases j <;> split_ifs <;> simp

theorem scale_total (c : ℝ) : (D.scale c).total I 0 S = c * D.total I 0 S := by
  unfold total
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [scale_lv]
  show D.wt p * _ = _
  ring

end Account

section InContract

open Account

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop} {ι : Type*} [DecidableEq ι] {D : Account ι} {I E S : Finset ι} {y c : ℝ} {R B : C.Law} {t : ℝ}

theorem total_le {κ : Type*} {P : Finset κ} {ω x x' : κ → ℝ} (hl : OnLots C (C.welfare R) (C.welfare B) P ω x x') (hm : ∑ i ∈ P, ω i * x' i ≤ ∑ i ∈ P, ω i * x i) :
    ∀ᶠ T in Filter.atTop, C.value T id B ≤ C.value T id R := by
  obtain ⟨k, r, h⟩ := hl
  refine h.mono fun T hT => ?_
  rw [PairModels.value_eq_valueP, PairModels.value_eq_valueP, (hT.2 id).1, (hT.2 id).2]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hm hT.1.le) _

theorem total_lt {κ : Type*} {P : Finset κ} {ω x x' : κ → ℝ} (hl : OnLots C (C.welfare R) (C.welfare B) P ω x x') (hm : ∑ i ∈ P, ω i * x' i < ∑ i ∈ P, ω i * x i) :
    ∀ᶠ T in Filter.atTop, C.value T id B < C.value T id R := by
  obtain ⟨k, r, h⟩ := hl
  refine h.mono fun T hT => ?_
  rw [PairModels.value_eq_valueP, PairModels.value_eq_valueP, (hT.2 id).1, (hT.2 id).2]
  exact add_lt_add_left (mul_lt_mul_of_pos_left hm hT.1) _

theorem ban_fails {b₀ : W.Being} {z : W.Liberty} (hz : ¬ C.free B b₀ z) (hl : ExactLift C B b₀ z R) (hR : R ∈ C.feasible) (hg : 0 ≤ D.gain I E)
    (lots : OnLots C (C.welfare R) (C.welfare B) (I ×ˢ (univ : Finset (Fin 4))) D.wt (D.lv y E) (D.lv y ∅)) : ¬ FreedomTest C compt B :=
  PairModels.freedom_fail hz hl hR (total_le lots (gain_iff.1 hg))

theorem fits_passes (hE : D.Fits I E) (hw : ∀ i ∈ I, 0 ≤ D.w i) {Z : Set W.Liberty}
    (other : ∀ b₀, ∀ z ∉ Z, ¬ C.free R b₀ z → ∀ L ∈ C.feasible, ExactLift C R b₀ z L → ∀ᶠ T in Filter.atTop, valueP C T id (judged C compt R L b₀) < C.value T id R)
    (force : ∀ b₀, ∀ z ∈ Z, ¬ C.free R b₀ z → ∀ L ∈ C.feasible, ExactLift C R b₀ z L → (∀ s, C.welfare R s b₀ ≤ C.welfare L s b₀) ∧
      ∃ S : Finset ι, OnLots C (C.welfare R) (C.welfare L) (I ×ˢ (univ : Finset (Fin 4))) D.wt (D.lv y E) (D.lv y S) ∧ ∃ i ∈ I, i ∈ S ∧ 0 < D.w i ∧ D.net i < 0) :
    FreedomTest C compt R := by
  intro b₀ z hz L hL hl
  by_cases hZ : z ∈ Z
  · obtain ⟨hh, S, lots, i, hi, hiS, hwi, hb⟩ := force b₀ z hZ hz L hL hl
    have e : judged C compt R L b₀ = C.welfare L := by
      funext s c
      unfold judged
      split_ifs with h
      · rw [h.1]; exact max_eq_left (hh s)
      · rfl
    rw [e]
    exact total_lt lots (best_strict hE hw hi hwi (Or.inr ⟨hb, hiS⟩))
  · exact other b₀ z hZ hz L hL hl

structure Case (C : Contract W) (R B : C.Law) (D : Account ι) (I E : Finset ι) (y c : ℝ) : Prop where
  hR : R ∈ C.feasible
  hB : B ∈ C.feasible
  hc : 0 ≤ c
  wel : OnLots C (C.welfare R) (C.welfare B) (I ×ˢ (univ : Finset (Fin 4))) D.wt (D.lv y E) (D.lv y ∅)
  suf : OnLots C (negS C R) (negS C B) (I ×ˢ (univ : Finset (Fin 4))) D.wt ((D.scale c).lv 0 E) ((D.scale c).lv 0 ∅)
  rights : RightsTest C R ↔ RightsTest C B

namespace Case

theorem not_prefers (k : Case C R B D I E y c) (hs : 0 < D.gain I E) : ¬ C.Prefers B R := fun h =>
  absurd ((prefersP_iff k.wel.symm).1 h).mean (not_le.2 (gain_pos_iff.1 hs))

theorem suffering (k : Case C R B D I E y c) (hs : 0 < D.gain I E) : (0 < c → ¬ PrefersP C (negS C B) (negS C R)) ∧ (c = 0 → ¬ SuperiorP C (negS C B) (negS C R)) := by
  refine ⟨fun hc h => ?_, fun hc h => ?_⟩
  · have h1 : (D.scale c).total I 0 E ≤ (D.scale c).total I 0 ∅ := ((prefersP_iff k.suf.symm).1 h).mean
    rw [scale_total, scale_total] at h1
    exact absurd (le_of_mul_le_mul_left h1 hc) (not_le.2 (gain_pos_iff.1 hs))
  · refine not_sup_of_same (fun p _ _ => ?_) ((superiorP_iff k.suf.symm).1 h)
    rw [scale_lv, scale_lv, hc, zero_mul, zero_mul]

theorem not_superior (k : Case C R B D I E y c) (hs : 0 < D.gain I E) : ¬ SuperiorP C (negS C B) (negS C R) := fun h' => by
  rcases k.hc.eq_or_lt with hc | hc
  · exact (k.suffering hs).2 hc.symm h'
  · exact (k.suffering hs).1 hc h'.1

end Case

theorem kept_on_evidence (k : Case C R B D I E y c) (hs : 0 < D.gain I E) (passes : FreedomTest C compt R) (fails : ¬ FreedomTest C compt B) :
    R ∈ kept C compt t R B ∧ (¬ (Floor C t B ∧ ¬ Floor C t R) → kept C compt t R B = {R}) := by
  by_cases h : C.Superior R B
  · rw [kept_of_superior k.hR k.hB h]; exact ⟨rfl, fun _ => rfl⟩
  · rw [kept_of_divided k.hR k.hB h fun h' => k.not_prefers hs h'.1]
    have a := ahead (t := t) (OrdinalSuffering.suff_pass_not (k.not_superior hs)) passes k.rights.2 (Or.inr fails)
    exact ⟨a.mem, a.2⟩

theorem prefers_on_average {β : Type*} {P : Finset β} {ω a : β → ℝ} {k : ℝ} (hE : D.Fits I E) (hw : ∀ i ∈ I, 0 ≤ D.w i) (hω : ∀ b ∈ P, 0 ≤ ω b) (hk : 0 ≤ k)
    (lots : OnLots C (C.welfare R) (C.welfare B) P ω (fun b => a b + k * D.total I y E) (fun b => a b + k * D.total I y S)) : C.Prefers R B :=
  (prefersP_iff lots).2 fun _ hφ => sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hφ.1 (add_le_add_right (mul_le_mul_of_nonneg_left (best hE hw S) hk) _)) (hω b hb)

theorem superior_on_average {β : Type*} {P : Finset β} {ω a : β → ℝ} {k : ℝ} (hE : D.Fits I E) (hw : ∀ i ∈ I, 0 ≤ D.w i) (hω : ∀ b ∈ P, 0 ≤ ω b) (hk : 0 < k)
    (lots : OnLots C (C.welfare R) (C.welfare B) P ω (fun b => a b + k * D.total I y E) (fun b => a b + k * D.total I y S)) {b : β} (hb : b ∈ P) (hωb : 0 < ω b)
    {i : ι} (hi : i ∈ I) (hwi : 0 < D.w i) (hd : (0 < D.net i ∧ i ∉ S) ∨ (D.net i < 0 ∧ i ∈ S)) : C.Superior R B :=
  (superior_iff lots).2 (sup_of_le hω (fun _ _ => add_le_add_right (mul_le_mul_of_nonneg_left (best hE hw S) hk.le) _) hb hωb (add_lt_add_right (mul_lt_mul_of_pos_left (best_strict hE hw hi hwi hd) hk) _))

end InContract

section Accounts

open OrderInForce Family Account

theorem undom_ahead {α : Type*} (Ps : List (α → Prop)) {a b : α} {Q : α → Prop} (hQ : Q ∈ Ps) (ha : Q a) (hb : ¬ Q b) :
    a ∈ undom Ps {a, b} ∧ ((∀ P ∈ Ps, P b → P a) → undom Ps {a, b} = {a}) := by
  have h1 : a ∈ undom Ps {a, b} := by
    refine ⟨Or.inl rfl, fun m hm hd => ?_⟩
    rcases hm with rfl | hm
    · obtain ⟨-, P, -, h3, h4⟩ := hd; exact h4 h3
    · rw [Set.mem_singleton_iff.1 hm] at hd; exact hb (hd.1 Q hQ ha)
  refine ⟨h1, fun H => Set.eq_singleton_iff_unique_mem.2 ⟨h1, fun l hl => ?_⟩⟩
  rcases hl.1 with h | h
  · exact h
  · rw [Set.mem_singleton_iff.1 h] at hl
    exact absurd ⟨H, Q, hQ, ha, hb⟩ (hl.2 a (Or.inl rfl))

variable {W : World} {L Θ : Type*} {M : Family W L Θ} {A : Set Θ} {compt : ∀ θ, (M.C θ).State → W.Being → Prop} {R B : L} {ι : Type*} [DecidableEq ι]
  {D : Θ → Account ι} {I E : Θ → Finset ι} {y : Θ → ℝ} {c t : ℝ}

theorem kept_across (hF : M.F = {R, B}) (H : ∀ θ ∈ A, Case (M.C θ) (M.law θ R) (M.law θ B) (D θ) (I θ) (E θ) (y θ) c)
    {θ₁ : Θ} (h₁ : θ₁ ∈ A) (hs : 0 < (D θ₁).gain (I θ₁) (E θ₁)) {Fr : L → Prop} (fR : Fr R) (fB : ¬ Fr B) :
    R ∈ M.order A (fun _ => False) Fr (M.RightsAll A fun _ => False) (M.FloorAll A t) ∧
      (¬ (M.FloorAll A t B ∧ ¬ M.FloorAll A t R) → M.order A (fun _ => False) Fr (M.RightsAll A fun _ => False) (M.FloorAll A t) = {R}) := by
  have hid : ∀ θ (v : (M.C θ).State → W.Being → ℝ), (M.C θ).apgProfile (fun _ => False) v = v := fun θ v => CoreOD.apgProfile_bot v
  have hw : ∀ θ l, M.welf (fun _ => False) θ l = (M.C θ).welfare (M.law θ l) := fun θ l => hid θ _
  have hp : ∀ θ l, M.suff (fun _ => False) θ l = negS (M.C θ) (M.law θ l) := fun θ l => hid θ _
  have k₁ := H θ₁ h₁

  have n1 : ¬ Family.Beats A (M.welf fun _ => False) B R := fun hb => by
    have := hb.1 θ₁ h₁
    rw [hw, hw] at this
    exact k₁.not_prefers hs this
  have n2 : ¬ Family.Beats A (M.suff fun _ => False) B R := fun hb => by
    rcases k₁.hc.eq_or_lt with hc | hc
    · obtain ⟨θ, hθ, h2⟩ := hb.2
      rw [hp, hp] at h2
      refine not_sup_of_same (fun p _ _ => ?_) ((superiorP_iff (H θ hθ).suf.symm).1 h2)
      rw [scale_lv, scale_lv, ← hc, zero_mul, zero_mul]
    · have := hb.1 θ₁ h₁
      rw [hp, hp] at this
      exact (k₁.suffering hs).1 hc this
  have rJ : R ∈ M.J A fun _ => False := ⟨by rw [hF]; exact Or.inl rfl, fun l' hl' hb => by
    rw [hF] at hl'
    rcases hl' with rfl | hl'
    · exact Beats.irrefl hb
    · rw [Set.mem_singleton_iff.1 hl'] at hb; exact n1 hb⟩
  have sub : ∀ l ∈ M.J A fun _ => False, l = R ∨ l = B := fun l hl => by
    have := hl.1; rw [hF] at this; exact this
  have sR : M.Suffering A (fun _ => False) R := fun l' hl' hb => by
    rcases sub l' hl' with rfl | rfl
    · exact absurd hb Beats.irrefl
    · exact absurd hb n2
  have rr : M.RightsAll A (fun _ => False) B → M.RightsAll A (fun _ => False) R := fun hr θ hθ => by
    have e : (M.C θ).apgProfile (fun _ => False) = id := funext fun v => hid θ v
    have := hr θ hθ
    rw [e] at this ⊢
    exact (H θ hθ).rights.2 this
  have mem : Fr ∈ List.ofFn ![M.Suffering A fun _ => False, Fr, M.RightsAll A fun _ => False, M.FloorAll A t] := List.mem_ofFn.2 ⟨1, rfl⟩
  unfold Family.order
  by_cases hB : B ∈ M.J A fun _ => False
  · have eJ : (M.J A fun _ => False) = {R, B} := Set.ext fun l => ⟨sub l, fun hl => by
      rcases hl with rfl | hl
      · exact rJ
      · rw [Set.mem_singleton_iff.1 hl]; exact hB⟩
    rw [eJ]
    obtain ⟨u1, u2⟩ := undom_ahead _ mem fR fB
    refine ⟨u1, fun hn => u2 fun P hP hPB => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hP
    fin_cases i
    · exact sR
    · exact absurd hPB fB
    · exact rr hPB
    · by_contra hR; exact hn ⟨hPB, hR⟩
  · have eJ : (M.J A fun _ => False) = {R} := Set.eq_singleton_iff_unique_mem.2 ⟨rJ, fun l hl => (sub l hl).resolve_right fun e => hB (e ▸ hl)⟩
    rw [eJ]
    have e : undom (List.ofFn ![M.Suffering A fun _ => False, Fr, M.RightsAll A fun _ => False, M.FloorAll A t]) {R} = {R} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨⟨rfl, fun m hm hd => by
        rw [Set.mem_singleton_iff.1 hm] at hd
        obtain ⟨-, P, -, h3, h4⟩ := hd
        exact h4 h3⟩, fun l hl => hl.1⟩
    rw [e]
    exact ⟨rfl, fun _ => rfl⟩

theorem kept_where_settled (hF : M.F = {R, B}) (H : ∀ θ ∈ A, Case (M.C θ) (M.law θ R) (M.law θ B) (D θ) (I θ) (E θ) (y θ) c)
    (hw : ∀ θ ∈ A, ∀ i ∈ I θ, 0 ≤ (D θ).w i) (fits : ∀ θ ∈ A, (D θ).Fits (I θ) (E θ)) {θ₁ : Θ} (h₁ : θ₁ ∈ A) (hs : (D θ₁).Helps (I θ₁))
    (passes : ∀ θ ∈ A, FreedomTest (M.C θ) (compt θ) (M.law θ R)) (fails : ∀ θ ∈ A, ¬ FreedomTest (M.C θ) (compt θ) (M.law θ B)) (Fr : L → Prop)
    (hall : ∀ l, (∀ θ ∈ A, FreedomTest (M.C θ) (compt θ) (M.law θ l)) → Fr l) (hone : ∀ l, Fr l → ∃ θ ∈ A, FreedomTest (M.C θ) (compt θ) (M.law θ l)) :
    R ∈ M.order A (fun _ => False) Fr (M.RightsAll A fun _ => False) (M.FloorAll A t) ∧
      (¬ (M.FloorAll A t B ∧ ¬ M.FloorAll A t R) → M.order A (fun _ => False) Fr (M.RightsAll A fun _ => False) (M.FloorAll A t) = {R}) :=
  kept_across hF H h₁ ((fits θ₁ h₁).gain_pos (hw θ₁ h₁) hs) (hall R passes) fun h => by
    obtain ⟨θ, hθ, h2⟩ := hone B h
    exact fails θ hθ h2

theorem kept_at_highest_share {D : Account ι} {I E : Finset ι} {u : Θ → ι → ℝ} (hF : M.F = {R, B}) (H : ∀ θ ∈ A, Case (M.C θ) (M.law θ R) (M.law θ B) (D.withShare (u θ)) I E (y θ) c)
    {θ₁ : Θ} (h₁ : θ₁ ∈ A) (fits : (D.withShare (u θ₁)).Fits I E) (hw : ∀ i ∈ I, 0 ≤ D.w i) (hs : (D.withShare (u θ₁)).Helps I)
    (passes : FreedomTest (M.C θ₁) (compt θ₁) (M.law θ₁ R)) (fails : ∀ θ ∈ A, ¬ FreedomTest (M.C θ) (compt θ) (M.law θ B)) :
    R ∈ M.order A (fun _ => False) (fun l => ∃ θ ∈ A, FreedomTest (M.C θ) (compt θ) (M.law θ l)) (M.RightsAll A fun _ => False) (M.FloorAll A t) ∧
      (¬ (M.FloorAll A t B ∧ ¬ M.FloorAll A t R) → M.order A (fun _ => False) (fun l => ∃ θ ∈ A, FreedomTest (M.C θ) (compt θ) (M.law θ l)) (M.RightsAll A fun _ => False) (M.FloorAll A t) = {R}) :=
  kept_across hF H h₁ (fits.gain_pos hw hs) ⟨θ₁, h₁, passes⟩ fun ⟨θ, hθ, h2⟩ => fails θ hθ h2

theorem kept_by_presumption {D : Account ι} {I E : Finset ι} {u : Θ → ι → ℝ} (hF : M.F = {R, B}) (H : ∀ θ ∈ A, Case (M.C θ) (M.law θ R) (M.law θ B) (D.withShare (u θ)) I E (y θ) c)
    {θ₁ : Θ} (h₁ : θ₁ ∈ A) (fits : (D.withShare (u θ₁)).Fits I E) (hw : ∀ i ∈ I, 0 ≤ D.w i) (hs : (D.withShare (u θ₁)).Helps I)
    (passes : FreedomTest (M.C θ₁) (compt θ₁) (M.law θ₁ R)) (fails : ¬ FreedomTest (M.C θ₁) (compt θ₁) (M.law θ₁ B)) :
    R ∈ M.order A (fun _ => False) (fun l => FreedomTest (M.C θ₁) (compt θ₁) (M.law θ₁ l)) (M.RightsAll A fun _ => False) (M.FloorAll A t) ∧
      (¬ (M.FloorAll A t B ∧ ¬ M.FloorAll A t R) → M.order A (fun _ => False) (fun l => FreedomTest (M.C θ₁) (compt θ₁) (M.law θ₁ l)) (M.RightsAll A fun _ => False) (M.FloorAll A t) = {R}) :=
  kept_across hF H h₁ (fits.gain_pos hw hs) passes fails

end Accounts

end Lex.ForceOnTheEvidence
