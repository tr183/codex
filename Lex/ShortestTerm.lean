import Lex.OneGainsOneLoses
import Lex.MinCascade

namespace Lex.ShortestTerm

open Finset Contract FiniteLots MinCascade

variable {ι : Type*} {P : Finset ι} {w e s : ι → ℝ} {d : ℝ → ι → ℝ} {p c α t t₀ u : ℝ}

def Pos (P : Finset ι) : Finset (ι × Bool) := P ×ˢ univ

def wt (w : ι → ℝ) (p : ℝ) (q : ι × Bool) : ℝ := w q.1 * if q.2 then p else 1 - p

noncomputable def pain (d : ℝ → ι → ℝ) (s : ι → ℝ) (α t : ℝ) (q : ι × Bool) : ℝ := -(d t q.1 + if q.2 then s q.1 * (α * t / 2) else 0)

noncomputable def level (e : ι → ℝ) (c α t : ℝ) (q : ι × Bool) : ℝ := e q.1 - c / t - if q.2 then α * t / 2 else 0

theorem sum_pos (f : ι × Bool → ℝ) : ∑ q ∈ Pos P, f q = ∑ i ∈ P, (f (i, true) + f (i, false)) := by
  unfold Pos; rw [sum_product]; exact sum_congr rfl fun i _ => Fintype.sum_bool _

theorem one_being_iff {b D S σ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hD : 0 < D) (hσ : 0 ≤ σ) :
    (∀ φ, Chooser φ → p * φ (-(b + (σ + S))) + (1 - p) * φ (-b) ≤ p * φ (-(b + D + σ)) + (1 - p) * φ (-(b + D))) ↔ D ≤ p * S := by
  by_cases hDS : D ≤ S
  · have h := OneGainsOneLoses.trade_weak_iff (m := p) (n := 1 - p) (a := -(b + (σ + S))) (g := S - D) (b := -(b + D)) (d := D) hp.le (by linarith) (by linarith) hD
    rw [show -(b + D) + D = -b by ring, show -(b + (σ + S)) + (S - D) = -(b + D + σ) by ring, show -b - -(b + (σ + S)) = σ + S by ring, min_eq_left (by linarith : S - D ≤ σ + S)] at h
    rw [h]
    exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩
  · refine iff_of_false (fun h => ?_) (by nlinarith)
    have := h id chooser_id
    simp only [id] at this
    nlinarith

private theorem being_weak {b D S σ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hS : 0 ≤ S) (hσ : 0 ≤ σ) (h : D ≤ p * S) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    p * φ (-(b + (σ + S))) + (1 - p) * φ (-b) ≤ p * φ (-(b + D + σ)) + (1 - p) * φ (-(b + D)) := by
  rcases le_or_gt D 0 with hD | hD
  · exact add_le_add (mul_le_mul_of_nonneg_left (hφ.1 (by linarith)) hp.le) (mul_le_mul_of_nonneg_left (hφ.1 (by linarith)) (by linarith))
  · exact (one_being_iff hp hp1 hD hσ).2 h φ hφ

private theorem being_strict {b D S σ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hσ : 0 ≤ σ) (k : ℝ) (hk : -(b + (σ + S)) < k) (hk1 : k ≤ -(b + D + σ)) :
    p * min (-(b + (σ + S))) k + (1 - p) * min (-b) k < p * min (-(b + D + σ)) k + (1 - p) * min (-(b + D)) k := by
  rw [min_eq_left hk.le, min_eq_right hk1, min_eq_right (by linarith : k ≤ -(b + D))]
  nlinarith [mul_pos hp (sub_pos.2 hk), mul_le_mul_of_nonneg_left (min_le_right (-b) k) (sub_nonneg.2 hp1.le)]

theorem shorter_superior (hw : ∀ i ∈ P, 0 < w i) (hs : ∀ i ∈ P, 0 ≤ s i) (hp : 0 < p) (hp1 : p < 1) (hα : 0 < α) (ht : 0 ≤ t) (htu : t < u)
    (h : ∀ i ∈ P, d t i - d u i ≤ p * (s i * (α * (u - t) / 2))) (some : ∃ i ∈ P, 0 < s i) : Sup (Pos P) (wt w p) (pain d s α t) (pain d s α u) := by
  have hS : ∀ i ∈ P, 0 ≤ s i * (α * (u - t) / 2) := fun i hi => mul_nonneg (hs i hi) (by have := mul_pos hα (sub_pos.2 htu); linarith)
  have hσ : ∀ i ∈ P, 0 ≤ s i * (α * t / 2) := fun i hi => mul_nonneg (hs i hi) (by positivity)
  have form : ∀ φ : ℝ → ℝ, (∑ q ∈ Pos P, wt w p q * φ (pain d s α u q) = ∑ i ∈ P, w i * (p * φ (-(d u i + (s i * (α * t / 2) + s i * (α * (u - t) / 2)))) + (1 - p) * φ (-(d u i)))) ∧
      ∑ q ∈ Pos P, wt w p q * φ (pain d s α t q) = ∑ i ∈ P, w i * (p * φ (-(d u i + (d t i - d u i) + s i * (α * t / 2))) + (1 - p) * φ (-(d u i + (d t i - d u i)))) := by
    intro φ
    constructor <;> rw [sum_pos] <;> refine sum_congr rfl fun i _ => ?_
    · simp only [wt, pain, ite_true, Bool.false_eq_true, ite_false, add_zero]
      rw [show s i * (α * t / 2) + s i * (α * (u - t) / 2) = s i * (α * u / 2) by ring]; ring
    · simp only [wt, pain, ite_true, Bool.false_eq_true, ite_false, add_zero]
      rw [show d u i + (d t i - d u i) = d t i by ring]; ring
  refine ⟨fun φ hφ => ?_, ?_⟩
  · rw [(form φ).1, (form φ).2]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (being_weak hp hp1 (hS i hi) (hσ i hi) (h i hi) hφ) (hw i hi).le
  · obtain ⟨j, hj, hsj⟩ := some
    have hSj : 0 < s j * (α * (u - t) / 2) := mul_pos hsj (by have := mul_pos hα (sub_pos.2 htu); linarith)
    refine ⟨_, chooser_min (-(d u j + (d t j - d u j) + s j * (α * t / 2))), ?_⟩
    have f1 := form fun x => min x (-(d u j + (d t j - d u j) + s j * (α * t / 2)))
    rw [f1.1, f1.2]
    refine sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (being_weak hp hp1 (hS i hi) (hσ i hi) (h i hi) (chooser_min _)) (hw i hi).le) ⟨j, hj, mul_lt_mul_of_pos_left ?_ (hw j hj)⟩
    refine being_strict hp hp1 (hσ j hj) _ ?_ le_rfl
    nlinarith [h j hj]

theorem longer_superior (hw : ∀ i ∈ P, 0 < w i) (hs : ∀ i ∈ P, 0 ≤ s i) (hp : 0 < p) (hp1 : p < 1) (hα : 0 < α) (htu : t < u)
    (h : ∀ i ∈ P, s i * (α * (u - t) / 2) ≤ d t i - d u i) (some : ∃ i ∈ P, 0 < s i) : Sup (Pos P) (wt w p) (pain d s α u) (pain d s α t) := by
  have hu : 0 < α * (u - t) / 2 := by have := mul_pos hα (sub_pos.2 htu); linarith
  obtain ⟨j, hj, hsj⟩ := some
  have hwt : ∀ q ∈ Pos P, 0 < wt w p q := fun q hq => mul_pos (hw _ (mem_product.1 hq).1) (by split_ifs <;> linarith)
  refine sup_of_le (fun q hq => (hwt q hq).le) (fun q hq => ?_) (j := (j, false)) (mem_product.2 ⟨hj, mem_univ _⟩) (hwt _ (mem_product.2 ⟨hj, mem_univ _⟩)) ?_
  · have hi := (mem_product.1 hq).1
    have h1 := h _ hi
    have h2 := mul_nonneg (hs _ hi) hu.le
    unfold pain
    split_ifs
    · have : s q.1 * (α * u / 2) = s q.1 * (α * t / 2) + s q.1 * (α * (u - t) / 2) := by ring
      linarith
    · linarith
  · have h1 := h j hj
    have h2 := mul_pos hsj hu
    simp only [pain, Bool.false_eq_true, ite_false]
    linarith

theorem bad_harm (hα : 0 < α) (h0 : 0 < t₀) (ht₀ : α * t₀ ^ 2 = 2 * c) (h : t₀ < t) : c / t₀ + α * t₀ / 2 < c / t + α * t / 2 := by
  have ht : 0 < t := h0.trans h
  have hc : c = α * t₀ ^ 2 / 2 := by linarith
  have e : c / t + α * t / 2 - (c / t₀ + α * t₀ / 2) = α * (t - t₀) ^ 2 / (2 * t) := by rw [hc]; field_simp; ring
  have : 0 < α * (t - t₀) ^ 2 / (2 * t) := by have := sub_pos.2 h; positivity
  linarith

def Suffering (P : Finset ι) (w e : ι → ℝ) (d : ℝ → ι → ℝ) (s : ι → ℝ) (p c α : ℝ) (S : Set ℝ) (t : ℝ) : Prop :=
  ∀ u ∈ S, Sup (Pos P) (wt w p) (pain d s α u) (pain d s α t) → Weak (Pos P) (wt w p) (level e c α t) (level e c α u)

def Floor (P : Finset ι) (e : ι → ℝ) (c α k t : ℝ) : Prop := ∀ q ∈ Pos P, k ≤ level e c α t q

theorem not_excused (hP : P.Nonempty) (hw : ∀ i ∈ P, 0 < w i) (hp : 0 < p) (hp1 : p < 1) (hα : 0 < α) (h0 : 0 < t₀) (ht₀ : α * t₀ ^ 2 = 2 * c) (h : t₀ < t) :
    ¬ Weak (Pos P) (wt w p) (level e c α t) (level e c α t₀) := by
  obtain ⟨j, hj, hmin⟩ := exists_min_image P e hP
  intro hW
  have hb := bad_harm hα h0 ht₀ h
  have hat : 0 < α * t₀ / 2 := by positivity
  set k := level e c α t₀ (j, true) with hk
  have hk' : k = e j - c / t₀ - α * t₀ / 2 := by simp only [hk, level, ite_true]
  have h1 := hW _ (chooser_min k)
  have hwt : ∀ q ∈ Pos P, 0 < wt w p q := fun q hq => mul_pos (hw _ (mem_product.1 hq).1) (by split_ifs <;> linarith)
  refine absurd h1 (not_le.2 (sum_lt_sum (fun q hq => mul_le_mul_of_nonneg_left ?_ (hwt q hq).le) ⟨(j, true), mem_product.2 ⟨hj, mem_univ _⟩, mul_lt_mul_of_pos_left ?_ (hwt _ (mem_product.2 ⟨hj, mem_univ _⟩))⟩))
  · have hq' := hmin _ (mem_product.1 hq).1
    rw [min_eq_right (show k ≤ level e c α t₀ q by rw [hk']; unfold level; split_ifs <;> linarith)]
    exact min_le_right _ _
  · rw [← hk, min_self]
    refine (min_le_left _ _).trans_lt ?_
    rw [hk']; simp only [level, ite_true]; linarith

theorem shortest_kept {S : Set ℝ} {k : ℝ} (hP : P.Nonempty) (hw : ∀ i ∈ P, 0 < w i) (hs : ∀ i ∈ P, 0 ≤ s i) (hp : 0 < p) (hp1 : p < 1) (hα : 0 < α) (h0 : 0 < t₀) (ht₀ : α * t₀ ^ 2 = 2 * c)
    (hS : t₀ ∈ S) (hS' : ∀ t ∈ S, t₀ ≤ t) (h : ∀ t ∈ S, ∀ i ∈ P, d t₀ i - d t i ≤ p * (s i * (α * (t - t₀) / 2))) (some : ∃ i ∈ P, 0 < s i) :
    undom [Suffering P w e d s p c α S, fun _ => True, fun _ => True, Floor P e c α k] S = {t₀} := by
  have better : ∀ t ∈ S, t ≠ t₀ → Sup (Pos P) (wt w p) (pain d s α t₀) (pain d s α t) := fun t ht hne =>
    shorter_superior hw hs hp hp1 hα h0.le (lt_of_le_of_ne (hS' t ht) (Ne.symm hne)) (h t ht) some
  have pass₀ : Suffering P w e d s p c α S t₀ := fun u hu hsup => by
    rcases eq_or_ne u t₀ with rfl | hne
    · exact absurd hsup not_sup_self
    · exact absurd hsup (better u hu hne).not_symm
  have fail : ∀ t ∈ S, t ≠ t₀ → ¬ Suffering P w e d s p c α S t := fun t ht hne hc =>
    not_excused hP hw hp hp1 hα h0 ht₀ (lt_of_le_of_ne (hS' t ht) (Ne.symm hne)) (hc t₀ hS (better t ht hne))
  have floor : ∀ t ∈ S, Floor P e c α k t → Floor P e c α k t₀ := fun t ht hf => by
    rcases eq_or_ne t t₀ with rfl | hne
    · exact hf
    intro q hq
    have h1 := hf (q.1, true) (mem_product.2 ⟨(mem_product.1 hq).1, mem_univ _⟩)
    have hb := bad_harm hα h0 ht₀ (lt_of_le_of_ne (hS' t ht) (Ne.symm hne))
    have hat : 0 < α * t₀ / 2 := by positivity
    simp only [level, ite_true] at h1
    unfold level
    split_ifs <;> linarith
  ext t
  constructor
  · rintro ⟨ht, hd⟩
    by_contra hne
    refine hd t₀ hS ⟨fun T hT hTt => ?_, _, List.mem_cons_self, pass₀, fail t ht hne⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl
    exacts [pass₀, trivial, trivial, floor t ht hTt]
  · rintro rfl
    refine ⟨hS, fun u hu ⟨h1, T, hT, hTu, hnT⟩ => ?_⟩
    have hu0 : u = t := by_contra fun hne => fail u hu hne (h1 _ List.mem_cons_self pass₀)
    rw [hu0] at hTu
    exact hnT hTu

theorem shortest_kept_plain {S : Set ℝ} {k : ℝ} {r : ι → ℝ} (hP : P.Nonempty) (hw : ∀ i ∈ P, 0 < w i) (hs : ∀ i ∈ P, 0 ≤ s i) (hp : 0 < p) (hp1 : p < 1) (hα : 0 < α) (h0 : 0 < t₀) (ht₀ : α * t₀ ^ 2 = 2 * c)
    (hS : t₀ ∈ S) (hS' : ∀ t ∈ S, t₀ ≤ t) (some : ∃ i ∈ P, 0 < s i) :
    undom [Suffering P w e (fun _ => r) s p c α S, fun _ => True, fun _ => True, Floor P e c α k] S = {t₀} :=
  shortest_kept hP hw hs hp hp1 hα h0 ht₀ hS hS' (fun t ht i hi => by
    rw [sub_self]
    exact mul_nonneg hp.le (mul_nonneg (hs i hi) (by have := mul_nonneg hα.le (sub_nonneg.2 (hS' t ht)); linarith))) some

example (k : ℝ) : undom [Suffering univ (fun _ : Fin 2 => 1) ![5, 3] (fun _ => 0) ![0, 1] (1 / 4) (1 / 2) 1 (Set.Icc 1 2), fun _ => True, fun _ => True, Floor univ ![5, 3] (1 / 2) 1 k] (Set.Icc 1 2) = {1} :=
  shortest_kept_plain univ_nonempty (fun _ _ => one_pos) (fun i _ => by fin_cases i <;> simp) (by norm_num) (by norm_num) one_pos one_pos (by norm_num) (by norm_num) (fun _ ht => ht.1) ⟨1, mem_univ _, by simp⟩

end Lex.ShortestTerm
