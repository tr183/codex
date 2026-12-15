import Lex.Basic
import Lex.ChooserFacts

open Finset

namespace Lex.WelfareExclusions

section Frame

variable {ι : Type*}

noncomputable def val (s : Finset ι) (w x : ι → ℝ) (φ : ℝ → ℝ) : ℝ := ∑ i ∈ s, w i * φ (x i)

def AllPrefer (s : Finset ι) (w x y : ι → ℝ) : Prop := ∀ φ, Chooser φ → val s w y φ ≤ val s w x φ

def Sup (s : Finset ι) (w x y : ι → ℝ) : Prop :=
  AllPrefer s w x y ∧ ∃ φ, Chooser φ ∧ val s w y φ < val s w x φ

def zero : ι → ℝ := fun _ => 0

theorem chooser_affine {φ : ℝ → ℝ} (hφ : Chooser φ) {κ : ℝ} (hκ : 0 < κ) (c : ℝ) :
    Chooser fun y => φ (κ * y + c) :=
  Chooser.comp_affine hφ hκ.le c

theorem val_zero (s : Finset ι) (w : ι → ℝ) (φ : ℝ → ℝ) :
    val s w zero φ = (∑ i ∈ s, w i) * φ 0 := by
  unfold val zero; rw [Finset.sum_mul]

theorem allPrefer_sure_iff (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < ∑ i ∈ s, w i) :
    AllPrefer s w zero x ↔ ∑ i ∈ s, w i * x i ≤ 0 := by
  constructor
  · intro h
    have := h id chooser_id
    simpa [val, zero] using this
  · intro h φ hφ
    set W := ∑ i ∈ s, w i with hWdef
    have h0 : ∀ i ∈ s, 0 ≤ w i / W := fun i hi => div_nonneg (hw i hi) hW.le
    have h1 : ∑ i ∈ s, w i / W = 1 := by rw [← Finset.sum_div]; exact div_self hW.ne'
    have hJ := hφ.2.le_map_sum h0 h1 (fun i _ => Set.mem_univ (x i))
    have e1 : ∑ i ∈ s, (w i / W) • φ (x i) = (∑ i ∈ s, w i * φ (x i)) / W := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_; rw [smul_eq_mul]; ring
    have e2 : ∑ i ∈ s, (w i / W) • x i = (∑ i ∈ s, w i * x i) / W := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_; rw [smul_eq_mul]; ring
    rw [e1, e2] at hJ
    have h3 : (∑ i ∈ s, w i * x i) / W ≤ 0 := by
      rw [div_le_iff₀ hW]; simpa using h
    have h4 : (∑ i ∈ s, w i * φ (x i)) / W ≤ φ 0 := le_trans hJ (hφ.1 h3)
    rw [div_le_iff₀ hW] at h4
    rw [val_zero]
    unfold val
    linarith [mul_comm (φ 0) W]

theorem cautious_lt (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hneg : ∃ i ∈ s, 0 < w i ∧ x i < 0) :
    val s w x (fun z => min z 0) < val s w zero (fun z => min z 0) := by
  obtain ⟨i, hi, hwi, hxi⟩ := hneg
  exact Chooser.cautious_lt_of_low_high (S := s) (p := w) (u := x) (v := Lex.WelfareExclusions.zero) (d := 0) hw hi
    hwi hxi (fun _ _ => le_rfl)

theorem not_allPrefer_of_below (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hneg : ∃ i ∈ s, 0 < w i ∧ x i < 0) : ¬ AllPrefer s w x zero := fun h =>
  absurd (h _ (chooser_min 0)) (not_le.2 (cautious_lt s w x hw hneg))

theorem allPrefer_lottery_iff (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    AllPrefer s w x zero ↔ ∀ i ∈ s, 0 < w i → 0 ≤ x i := by
  constructor
  · intro h i hi hwi
    by_contra hx
    exact not_allPrefer_of_below s w x hw ⟨i, hi, hwi, not_le.1 hx⟩ h
  · intro h φ hφ
    unfold val zero
    refine Finset.sum_le_sum fun i hi => ?_
    rcases (hw i hi).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · exact mul_le_mul_of_nonneg_left (hφ.1 (h i hi h0)) h0.le

theorem allPrefer_zero_of_nonpos (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hx : ∀ i ∈ s, x i ≤ 0) : AllPrefer s w zero x := by
  intro φ hφ
  unfold val zero
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (hx i hi)) (hw i hi)

theorem val_id (s : Finset ι) (w x : ι → ℝ) : val s w x id = ∑ i ∈ s, w i * x i := rfl

end Frame

structure Harm (ι : Type*) where
  s : Finset ι
  w : ι → ℝ
  g : ι → ℝ
  h : ι → ℝ
  c : ι → ℝ
  w_nonneg : ∀ i ∈ s, 0 ≤ w i
  g_nonneg : ∀ i, 0 ≤ g i
  h_nonneg : ∀ i, 0 ≤ h i
  c_nonneg : ∀ i, 0 ≤ c i

namespace Harm

variable {ι : Type*} (R : Harm ι)

def counted : ι → ℝ := fun i => R.g i - (R.h i + R.c i)

def excluded : ι → ℝ := fun i => -(R.h i + R.c i)

theorem excluded_allPrefer : AllPrefer R.s R.w zero R.excluded :=
  allPrefer_zero_of_nonpos _ _ _ R.w_nonneg fun i _ => by
    unfold excluded; linarith [R.h_nonneg i, R.c_nonneg i]

theorem excluded_superior (hv : ∃ i ∈ R.s, 0 < R.w i ∧ 0 < R.h i + R.c i) :
    Sup R.s R.w zero R.excluded := by
  refine ⟨R.excluded_allPrefer, _, chooser_min 0, ?_⟩
  obtain ⟨i, hi, hwi, hl⟩ := hv
  exact cautious_lt _ _ _ R.w_nonneg ⟨i, hi, hwi, by unfold excluded; linarith⟩

theorem permit_not_allPrefer (hv : ∃ i ∈ R.s, 0 < R.w i ∧ R.g i < R.h i + R.c i) :
    ¬ AllPrefer R.s R.w R.counted zero := by
  obtain ⟨i, hi, hwi, hl⟩ := hv
  exact not_allPrefer_of_below _ _ _ R.w_nonneg ⟨i, hi, hwi, by unfold counted; linarith⟩

theorem sum_counted : ∑ i ∈ R.s, R.w i * R.counted i =
    ∑ i ∈ R.s, R.w i * R.g i - ∑ i ∈ R.s, R.w i * (R.h i + R.c i) := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; unfold counted; ring

theorem counted_allPrefer_iff (hW : 0 < ∑ i ∈ R.s, R.w i) :
    AllPrefer R.s R.w zero R.counted ↔ ∑ i ∈ R.s, R.w i * R.g i ≤ ∑ i ∈ R.s, R.w i * (R.h i + R.c i) := by
  rw [allPrefer_sure_iff _ _ _ R.w_nonneg hW, sum_counted]; constructor <;> intro h <;> linarith

theorem counted_superior_iff (hW : 0 < ∑ i ∈ R.s, R.w i)
    (hv : ∃ i ∈ R.s, 0 < R.w i ∧ R.g i < R.h i + R.c i) :
    Sup R.s R.w zero R.counted ↔ ∑ i ∈ R.s, R.w i * R.g i ≤ ∑ i ∈ R.s, R.w i * (R.h i + R.c i) := by
  constructor
  · intro h; exact (R.counted_allPrefer_iff hW).1 h.1
  · intro h
    refine ⟨(R.counted_allPrefer_iff hW).2 h, _, chooser_min 0, ?_⟩
    obtain ⟨i, hi, hwi, hl⟩ := hv
    exact cautious_lt _ _ _ R.w_nonneg ⟨i, hi, hwi, by unfold counted; linarith⟩

theorem idle_iff (hW : 0 < ∑ i ∈ R.s, R.w i) (hv : ∃ i ∈ R.s, 0 < R.w i ∧ R.g i < R.h i + R.c i) :
    (Sup R.s R.w zero R.counted ↔ Sup R.s R.w zero R.excluded) ↔
      ∑ i ∈ R.s, R.w i * R.g i ≤ ∑ i ∈ R.s, R.w i * (R.h i + R.c i) := by
  have hex : Sup R.s R.w zero R.excluded := by
    obtain ⟨i, hi, hwi, hl⟩ := hv
    exact R.excluded_superior ⟨i, hi, hwi, by linarith [R.g_nonneg i]⟩
  rw [R.counted_superior_iff hW hv]
  exact ⟨fun h => h.2 hex, fun h => ⟨fun _ => hex, fun _ => h⟩⟩

theorem counted_split (hagg : ∑ i ∈ R.s, R.w i * (R.h i + R.c i) < ∑ i ∈ R.s, R.w i * R.g i)
    (hv : ∃ i ∈ R.s, 0 < R.w i ∧ R.g i < R.h i + R.c i) :
    ¬ AllPrefer R.s R.w zero R.counted ∧ ¬ AllPrefer R.s R.w R.counted zero := by
  refine ⟨fun h => ?_, R.permit_not_allPrefer hv⟩
  have := h id chooser_id
  rw [val_id, val_id, sum_counted] at this
  simp only [zero, mul_zero, Finset.sum_const_zero] at this
  linarith

theorem aggregate_decomp :
    ∑ i ∈ R.s, R.w i * R.counted i =
      ∑ i ∈ R.s.filter (fun i => R.h i + R.c i ≤ R.g i), R.w i * R.counted i -
        ∑ i ∈ R.s.filter (fun i => ¬ (R.h i + R.c i ≤ R.g i)), R.w i * (-R.counted i) := by
  rw [← Finset.sum_filter_add_sum_filter_not R.s (fun i => R.h i + R.c i ≤ R.g i)]
  simp only [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]

theorem step1_keeps_ban (σ : ι → ℝ) (hσ : ∀ i, 0 ≤ σ i) (hsuf : ∃ i ∈ R.s, 0 < R.w i ∧ 0 < σ i) :
    Sup R.s R.w zero (fun i => -σ i) := by
  refine ⟨allPrefer_zero_of_nonpos _ _ _ R.w_nonneg fun i _ => by linarith [hσ i], _, chooser_min 0, ?_⟩
  obtain ⟨i, hi, hwi, hs⟩ := hsuf
  exact cautious_lt _ _ _ R.w_nonneg ⟨i, hi, hwi, by linarith⟩

end Harm

theorem oneoff_split {g h : ℝ} (hh : 0 < h) (hg : h < g) :
    let R : Harm (Fin 2) := ⟨Finset.univ, fun _ => 1, ![g, 0], ![0, h], fun _ => 0,
      fun _ _ => zero_le_one, fun i => by fin_cases i <;> simp <;> linarith,
      fun i => by fin_cases i <;> simp <;> linarith, fun _ => le_rfl⟩
    ¬ AllPrefer R.s R.w zero R.counted ∧ ¬ AllPrefer R.s R.w R.counted zero := by
  intro R
  apply R.counted_split
  · simp [R, Fin.sum_univ_two]; linarith
  · exact ⟨1, Finset.mem_univ _, by simp [R], by simp [R]; linarith⟩

section Errors

theorem pair_spread {φ : ℝ → ℝ} (hφ : Chooser φ) {x y z w : ℝ} (hxy : x ≤ y) (hyw : y ≤ w) (hxz : x ≤ z)
    (hzw : z ≤ w) (hs : y + z = x + w) : φ x + φ w ≤ φ y + φ z :=
  Chooser.two_point_spread hφ hxy hxz hs.ge

theorem error_excluded {φ : ℝ → ℝ} (hφ : Chooser φ) {a b t k m : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) (hm : 0 ≤ m) :
    φ (a - t - k) + φ (b - m) ≤ φ a + φ b :=
  add_le_add (hφ.1 (by linarith)) (hφ.1 (by linarith))

theorem error_level_or_regressive {φ : ℝ → ℝ} (hφ : Chooser φ) {a b t k m : ℝ} (hab : a ≤ b) (ht : 0 ≤ t)
    (hk : 0 ≤ k) (hm : 0 ≤ m) : φ (a - t - k) + φ (b + t - m) ≤ φ a + φ b := by
  have h1 : φ (a - t - k) ≤ φ (a - t) := hφ.1 (by linarith)
  have h2 : φ (b + t - m) ≤ φ (b + t) := hφ.1 (by linarith)
  have h3 := pair_spread hφ (x := a - t) (y := a) (z := b) (w := b + t) (by linarith) (by linarith)
    (by linarith) (by linarith) (by ring)
  linarith

theorem error_progressive {φ : ℝ → ℝ} (hφ : Chooser φ) {a b t : ℝ} (ht : 0 ≤ t) (hr : b + t ≤ a - t) :
    φ a + φ b ≤ φ (a - t) + φ (b + t) := by
  have := pair_spread hφ (x := b) (y := b + t) (z := a - t) (w := a) (by linarith) (by linarith) (by linarith)
    (by linarith) (by ring)
  linarith

theorem error_progressive_strict {a b t : ℝ} (ht : 0 < t) (hr : b + t ≤ a - t) :
    min a (b + t) + min b (b + t) < min (a - t) (b + t) + min (b + t) (b + t) := by
  rw [min_eq_right (by linarith : b + t ≤ a), min_eq_left (by linarith : b ≤ b + t),
    min_eq_right hr, min_self]
  linarith

theorem error_dissipation_iff {a b t k m : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) (hm : 0 ≤ m)
    (hr : b + t - m ≤ a - t - k) :
    (∀ φ, Chooser φ → φ (a - t - k) + φ (b + t - m) ≤ φ a + φ b) ↔ t ≤ m := by
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have := h _ (chooser_min (b + t - m))
    rw [min_eq_right hr, min_self, min_eq_right (by linarith : b + t - m ≤ a),
      min_eq_left (by linarith : b ≤ b + t - m)] at this
    linarith
  · intro htm φ hφ
    exact add_le_add (hφ.1 (by linarith)) (hφ.1 (by linarith))

end Errors

structure Disap (ι : Type*) where
  s : Finset ι
  w : ι → ℝ
  f : ι → ℝ
  D : ι → ℝ
  w_nonneg : ∀ i ∈ s, 0 ≤ w i
  f_nonneg : ∀ i, 0 ≤ f i
  D_nonneg : ∀ i, 0 ≤ D i

namespace Disap

variable {ι : Type*} (P : Disap ι)

def counted : ι → ℝ := fun i => P.f i - P.D i

def excluded : ι → ℝ := P.f

theorem excluded_superior (hf : ∃ i ∈ P.s, 0 < P.w i ∧ 0 < P.f i) : Sup P.s P.w P.excluded zero := by
  refine ⟨(allPrefer_lottery_iff _ _ _ P.w_nonneg).2 fun i _ _ => P.f_nonneg i, id, chooser_id, ?_⟩
  unfold val zero excluded
  apply Finset.sum_lt_sum
  · intro i hi; simpa using mul_nonneg (P.w_nonneg i hi) (P.f_nonneg i)
  · obtain ⟨i, hi, hwi, hfi⟩ := hf
    exact ⟨i, hi, by simpa using mul_pos hwi hfi⟩

theorem counted_free_iff : AllPrefer P.s P.w P.counted zero ↔ ∀ i ∈ P.s, 0 < P.w i → P.D i ≤ P.f i := by
  rw [allPrefer_lottery_iff _ _ _ P.w_nonneg]
  exact ⟨fun h i hi hw => by have := h i hi hw; unfold counted at this; linarith,
    fun h i hi hw => by have := h i hi hw; unfold counted; linarith⟩

theorem sum_counted : ∑ i ∈ P.s, P.w i * P.counted i = ∑ i ∈ P.s, P.w i * P.f i - ∑ i ∈ P.s, P.w i * P.D i := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; unfold counted; ring

theorem counted_ban_iff (hW : 0 < ∑ i ∈ P.s, P.w i) :
    AllPrefer P.s P.w zero P.counted ↔ ∑ i ∈ P.s, P.w i * P.f i ≤ ∑ i ∈ P.s, P.w i * P.D i := by
  rw [allPrefer_sure_iff _ _ _ P.w_nonneg hW, sum_counted]; constructor <;> intro h <;> linarith

theorem counted_ban_superior (hW : 0 < ∑ i ∈ P.s, P.w i)
    (hlt : ∑ i ∈ P.s, P.w i * P.f i < ∑ i ∈ P.s, P.w i * P.D i) : Sup P.s P.w zero P.counted := by
  refine ⟨(P.counted_ban_iff hW).2 hlt.le, id, chooser_id, ?_⟩
  rw [val_id, val_id, sum_counted]
  simp only [zero, mul_zero, Finset.sum_const_zero]
  linarith

theorem counted_free_justified (hlt : ∑ i ∈ P.s, P.w i * P.D i < ∑ i ∈ P.s, P.w i * P.f i) :
    ¬ AllPrefer P.s P.w zero P.counted := fun h => by
  have := h id chooser_id
  rw [val_id, val_id, sum_counted] at this
  simp only [zero, mul_zero, Finset.sum_const_zero] at this
  linarith

theorem sen (hall : ∀ i ∈ P.s, P.f i < P.D i) (hpos : ∃ i ∈ P.s, 0 < P.w i) : Sup P.s P.w zero P.counted := by
  refine ⟨allPrefer_zero_of_nonpos _ _ _ P.w_nonneg fun i hi => by
    unfold counted; linarith [hall i hi], id, chooser_id, ?_⟩
  unfold val zero counted
  apply Finset.sum_lt_sum
  · intro i hi; simp only [id, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (P.w_nonneg i hi) (by linarith [hall i hi])
  · obtain ⟨i, hi, hwi⟩ := hpos
    exact ⟨i, hi, by simp only [id, mul_zero]; exact mul_neg_of_pos_of_neg hwi (by linarith [hall i hi])⟩

theorem claims_loss (r : ι → ℝ) (_hr : ∀ i, P.D i ≤ r i)
    (_hban : ∑ i ∈ P.s, P.w i * P.f i < ∑ i ∈ P.s, P.w i * r i)
    (hle : ∀ i ∈ P.s, P.D i ≤ P.f i) (hstrict : ∃ i ∈ P.s, 0 < P.w i ∧ P.D i < P.f i) :
    Sup P.s P.w P.counted zero := by
  refine ⟨P.counted_free_iff.2 fun i hi _ => hle i hi, id, chooser_id, ?_⟩
  unfold val zero counted
  apply Finset.sum_lt_sum
  · intro i hi; simp only [id, mul_zero]
    exact mul_nonneg (P.w_nonneg i hi) (by linarith [hle i hi])
  · obtain ⟨i, hi, hwi, hs⟩ := hstrict
    exact ⟨i, hi, by simp only [id, mul_zero]; exact mul_pos hwi (by linarith)⟩

end Disap

theorem sen_two :
    let P : Disap (Fin 2) := ⟨Finset.univ, fun _ => 1, fun _ => 1, fun _ => 2,
      fun _ _ => zero_le_one, fun _ => zero_le_one, fun _ => zero_le_two⟩
    Sup P.s P.w zero P.counted ∧ Sup P.s P.w P.excluded zero := by
  intro P
  refine ⟨P.sen (fun _ _ => by norm_num [P]) ⟨0, Finset.mem_univ _, by simp [P]⟩,
    P.excluded_superior ⟨0, Finset.mem_univ _, by simp [P], by simp [P]⟩⟩

theorem claims_two :
    let P : Disap (Fin 2) := ⟨Finset.univ, fun _ => 1, fun _ => 1, fun _ => 1 / 2,
      fun _ _ => zero_le_one, fun _ => zero_le_one, fun _ => by norm_num⟩
    (∑ i ∈ P.s, P.w i * P.f i < ∑ i ∈ P.s, P.w i * (fun _ => (2 : ℝ)) i) ∧ Sup P.s P.w P.counted zero := by
  intro P
  have hban : ∑ i ∈ P.s, P.w i * P.f i < ∑ i ∈ P.s, P.w i * (fun _ => (2 : ℝ)) i := by
    norm_num [P]
  exact ⟨hban, P.claims_loss (fun _ => 2) (fun _ => by norm_num [P]) hban
    (fun _ _ => by norm_num [P]) ⟨0, Finset.mem_univ _, by simp [P], by norm_num [P]⟩⟩

section Kinds

variable {ι κι : Type*}

theorem one_kind_idle (sH : Finset ι) (wH hH : ι → ℝ) (sU : Finset κι) (wU a b : κι → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (c : ℝ) :
    (∀ φ, Chooser φ → val sH wH hH φ + val sU wU (fun i => κ * b i + c) φ ≤
        val sH wH hH φ + val sU wU (fun i => κ * a i + c) φ) ↔
      AllPrefer sU wU a b := by
  constructor
  · intro h φ hφ
    have hψ := chooser_affine hφ (inv_pos.2 hκ) (-(c / κ))
    have := h _ hψ
    rw [add_le_add_iff_left] at this
    have e : ∀ y, κ⁻¹ * (κ * y + c) + -(c / κ) = y := fun y => by field_simp; ring
    simpa only [val, e] using this
  · intro h φ hφ
    rw [add_le_add_iff_left]
    exact h _ (chooser_affine hφ hκ c)

theorem pointwise_idle (sH : Finset ι) (wH aH bH : ι → ℝ) (sU : Finset κι) (wU aU bU : κι → ℝ)
    (hwH : ∀ i ∈ sH, 0 ≤ wH i) (hwU : ∀ i ∈ sU, 0 ≤ wU i) (hH : ∀ i ∈ sH, bH i ≤ aH i)
    (hU : ∀ i ∈ sU, bU i ≤ aU i) {ν : ℝ → ℝ} (hν : Monotone ν) :
    ∀ φ, Chooser φ → val sH wH bH φ + val sU wU (fun i => ν (bU i)) φ ≤
      val sH wH aH φ + val sU wU (fun i => ν (aU i)) φ := by
  intro φ hφ
  unfold val
  exact add_le_add (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (hH i hi)) (hwH i hi))
    (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (hν (hU i hi))) (hwU i hi))

theorem affine_ends (A B : ℝ) {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) :
    (∀ κ ∈ Set.Icc k₁ k₂, A + κ * B ≤ 0) ↔ (A + k₁ * B ≤ 0 ∧ A + k₂ * B ≤ 0) := by
  constructor
  · intro h; exact ⟨h k₁ ⟨le_rfl, hk⟩, h k₂ ⟨hk, le_rfl⟩⟩
  · rintro ⟨h1, h2⟩ κ ⟨hκ1, hκ2⟩
    rcases le_total 0 B with hB | hB
    · nlinarith
    · nlinarith

noncomputable def before (κ : ℝ) (φ : ℝ → ℝ) : ℝ := φ (κ * 1) + φ 10
noncomputable def after (κ : ℝ) (φ : ℝ → ℝ) : ℝ := φ (κ * 2) + φ 9

theorem cross_kind_one :
    (∀ φ, Chooser φ → before 1 φ ≤ after 1 φ) ∧ before 1 (fun z => min z 2) < after 1 (fun z => min z 2) := by
  refine ⟨fun φ hφ => ?_, ?_⟩
  · unfold before after
    have := pair_spread hφ (x := 1) (y := 2) (z := 9) (w := 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    simpa [add_comm] using this
  · unfold before after; norm_num

theorem cross_kind_half : after (1 / 2) id < before (1 / 2) id := by
  unfold before after; norm_num

theorem cross_kind_split (K : Set ℝ) (h1 : (1 : ℝ) ∈ K) (h2 : (1 / 2 : ℝ) ∈ K) :
    ¬ (∀ κ ∈ K, ∀ φ, Chooser φ → before κ φ ≤ after κ φ) ∧
      ¬ (∀ κ ∈ K, ∀ φ, Chooser φ → after κ φ ≤ before κ φ) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact absurd (h _ h2 id chooser_id) (not_le.2 cross_kind_half)
  · exact absurd (h _ h1 _ (chooser_min 2)) (not_le.2 cross_kind_one.2)

end Kinds

end Lex.WelfareExclusions
