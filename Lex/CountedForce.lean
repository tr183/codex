import Lex.ExpectedForce
import Lex.ForceOnTheEvidence

namespace Lex.CountedForce

open Finset FiniteLots Contract ForceFormula

section Rule

variable {ι : Type*} {P : Finset ι} {v u c : ι → ℝ} {a b h q : ℝ}

def counted (v u : ι → ℝ) (q : ℝ) (o : Option ι) : ℝ := o.elim q fun i => v i * u i

def forced (a b : ℝ) (c : ι → ℝ) (o : Option ι) : ℝ := o.elim b fun i => a - c i

def unforced (a b h : ℝ) (o : Option ι) : ℝ := o.elim (b - h) fun _ => a

theorem accept_iff (hv : ∀ i ∈ P, 0 ≤ v i) (hu : ∀ i ∈ P, 0 ≤ u i) (hc : ∀ i ∈ P, 0 ≤ c i) (hq : 0 ≤ q) (hh : 0 ≤ h) (some_loss : ∃ i ∈ P, 0 < v i * u i ∧ 0 < c i) :
    Weak (insertNone P) (counted v u q) (forced a b c) (unforced a b h) ↔ (∀ i ∈ P, 0 < v i * u i → 0 < c i → b - h ≤ a - c i) ∧ ∑ i ∈ P, v i * u i * c i ≤ q * min h (a - (b - h)) := by
  rw [← ExpectedForce.accepted_iff (v := fun i => v i * u i) (fun i hi => mul_nonneg (hv i hi) (hu i hi)) hc hq hh some_loss]
  refine forall₂_congr fun φ _ => ?_
  rw [sum_insertNone, sum_insertNone]
  simp only [counted, forced, unforced, Option.elim, mul_sub, sum_sub_distrib]
  constructor <;> intro h <;> linarith

theorem from_level (hv : ∀ i ∈ P, 0 ≤ v i) (hu : ∀ i ∈ P, 0 ≤ u i) (hc : ∀ i ∈ P, 0 ≤ c i) (hq : 0 ≤ q) (hh : 0 ≤ h) (some_loss : ∃ i ∈ P, 0 < v i * u i ∧ 0 < c i) :
    Weak (insertNone P) (counted v u q) (forced a a c) (unforced a a h) ↔ (∀ i ∈ P, 0 < v i * u i → 0 < c i → c i ≤ h) ∧ ∑ i ∈ P, v i * u i * c i ≤ q * h := by
  rw [accept_iff hv hu hc hq hh some_loss, sub_sub_cancel, min_self]
  exact and_congr_left' (forall₂_congr fun i _ => forall₂_congr fun _ _ => sub_le_sub_iff_left a)

theorem total_iff : ∑ o ∈ insertNone P, counted v u q o * unforced a b h o ≤ ∑ o ∈ insertNone P, counted v u q o * forced a b c o ↔ ∑ i ∈ P, v i * u i * c i ≤ q * h := by
  rw [sum_insertNone, sum_insertNone]
  simp only [counted, forced, unforced, Option.elim, mul_sub, sum_sub_distrib]
  constructor <;> intro h <;> linarith

theorem any_levels (h0 : ∀ i ∈ P, v i * u i = 0) (x y : ι → ℝ) (hq : 0 < q) (hh : 0 < h) :
    Sup (insertNone P) (counted v u q) (fun o => o.elim b x) (fun o => o.elim (b - h) y) := by
  have e : ∀ (φ : ℝ → ℝ) (d : ℝ) (z : ι → ℝ), ∑ o ∈ insertNone P, counted v u q o * φ (o.elim d z) = q * φ d := fun φ d z => by
    rw [sum_insertNone]
    refine (congrArg (q * φ d + ·) (sum_eq_zero fun i hi => ?_)).trans (add_zero _)
    show v i * u i * _ = 0
    rw [h0 i hi, zero_mul]
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [e, e]
    exact mul_le_mul_of_nonneg_left (hφ.1 (by linarith)) hq.le
  · rw [e, e]
    exact mul_lt_mul_of_pos_left (by simp only [id]; linarith) hq

end Rule

section Rules

variable {u s f c a b h q A D H L k d r v : ℝ}

theorem one_group (hv : 0 < v * u) (hv0 : 0 ≤ v) (hu : 0 ≤ u) (hf : 0 < f) (hq : 0 ≤ q) (hh : 0 ≤ h) :
    Weak (insertNone (univ : Finset Unit)) (counted (fun _ => v) (fun _ => u) q) (forced a a fun _ => f) (unforced a a h) ↔ f ≤ h ∧ v * u * f ≤ q * h := by
  rw [from_level (fun _ _ => hv0) (fun _ _ => hu) (fun _ _ => hf.le) hq hh ⟨(), mem_univ _, hv, hf⟩]
  simp [hv, hf]

theorem stand_needed (hc : 0 < c) (x y : ℝ) : Sup (insertNone (univ : Finset Unit)) (counted (fun _ => s) (fun _ => 0) 1) (fun o => o.elim b fun _ => x) (fun o => o.elim (b - c) fun _ => y) :=
  any_levels (fun _ _ => mul_zero _) _ _ one_pos hc

theorem stand_iff (hs : 0 < s) (hu : 0 < u) (hf : 0 < f) (hc : 0 ≤ c) :
    Weak (insertNone (univ : Finset Unit)) (counted (fun _ => s) (fun _ => u) 1) (forced a a fun _ => f) (unforced a a c) ↔ f ≤ c ∧ s * u * f ≤ c := by
  rw [one_group (mul_pos hs hu) hs.le hu.le hf zero_le_one hc, one_mul]

theorem stand_total : ∑ o ∈ insertNone (univ : Finset Unit), counted (fun _ => s) (fun _ => u) 1 o * unforced a b c o ≤ ∑ o ∈ insertNone (univ : Finset Unit), counted (fun _ => s) (fun _ => u) 1 o * forced a b (fun _ => f) o ↔ s * u * f ≤ c := by
  rw [total_iff, one_mul]
  simp

theorem stand_divided : (1 : ℝ) * (1 / 100) * 1 ≤ 1 / 50 ∧ ¬ Weak (insertNone (univ : Finset Unit)) (counted (fun _ => (1 : ℝ)) (fun _ => 1 / 100) 1) (forced a a fun _ => 1) (unforced a a (1 / 50)) := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := ((stand_iff one_pos (by norm_num) one_pos (by norm_num)).1 h).1
  norm_num at this

theorem war_iff (hv : 0 < v) (hu : 0 < u) (hf : 0 < f) (hq : 0 ≤ q) (hh : 0 ≤ h) :
    Weak (insertNone (univ : Finset Unit)) (counted (fun _ => v) (fun _ => u) q) (forced a b fun _ => f) (unforced a b h) ↔ b - h ≤ a - f ∧ v * u * f ≤ q * min h (a - (b - h)) := by
  rw [accept_iff (fun _ _ => hv.le) (fun _ _ => hu.le) (fun _ _ => hf.le) hq hh ⟨(), mem_univ _, mul_pos hv hu, hf⟩]
  simp [mul_pos hv hu, hf]

theorem war_any (hq : 0 < q) (hh : 0 < h) (x y : ℝ) : Sup (insertNone (univ : Finset Unit)) (counted (fun _ => v) (fun _ => 0) q) (fun o => o.elim b fun _ => x) (fun o => o.elim (b - h) fun _ => y) :=
  any_levels (fun _ _ => mul_zero _) _ _ hq hh

theorem three_groups (hD : 0 ≤ D) (hu : u * f < H) : (1 - q) * D + q * u * f < q * H ↔ D / (D + (H - u * f)) < q := by
  have := ForceOnTheEvidence.more_iff (A := H) (f := f) (h := D) (u := u) (q := q) hD hu
  unfold ForceOnTheEvidence.worth Defences.handBelief at this
  rw [← this, sub_pos]

theorem belief_iff (h0 : 0 < q) (h1 : q < 1) (hu : 0 < u) (hD : 0 < D) (hf : 0 < f) (hH : 0 ≤ H) :
    Weak (insertNone (univ : Finset (Fin 2))) (counted ![1 - q, q] ![1, u] q) (forced a a ![D, f]) (unforced a a H) ↔ D ≤ H ∧ f ≤ H ∧ (1 - q) * D + q * u * f ≤ q * H := by
  have h1' : 0 < 1 - q := sub_pos.2 h1
  rw [from_level (fun i _ => by fin_cases i <;> simp [h0.le, h1.le]) (fun i _ => by fin_cases i <;> simp [hu.le]) (fun i _ => by fin_cases i <;> simp [hD.le, hf.le]) h0.le hH
    ⟨0, mem_univ _, by simpa using h1, by simpa using hD⟩]
  simp only [mem_univ, forall_true_left, Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, h1', hD, mul_pos h0 hu, hf, and_assoc]

theorem rest_iff (hu : 0 < u) (hL : 0 < L) (hk : 0 ≤ k) (hH : 0 ≤ H) :
    Weak (insertNone (univ : Finset Unit)) (counted (fun _ => (1 : ℝ)) (fun _ => u) k) (forced a a fun _ => L) (unforced a a H) ↔ L ≤ H ∧ u * L ≤ k * H := by
  rw [one_group (by linarith) zero_le_one hu.le hL hk hH, one_mul]

theorem hold_iff (hd : 0 ≤ d) (hu : u * d < A) : (1 - r) * d + r * u * d ≤ r * A ↔ d / (d + (A - u * d)) ≤ r := by
  have := ForceOnTheEvidence.enough_iff (A := A) (f := d) (h := d) (u := u) (q := r) hd hu
  unfold ForceOnTheEvidence.worth Defences.handBelief at this
  rw [← this, sub_nonneg]

theorem hold_full (hA : 0 < A) : (1 - r) * d + r * 1 * d ≤ r * A ↔ d / A ≤ r := by
  rw [div_le_iff₀ hA]
  constructor <;> intro h <;> linarith

theorem hold_easier (hd : 0 < d) (hu : u < 1) (hdA : d < A) : d / (d + (A - u * d)) < d / A := by
  have hA := hd.trans hdA
  have h1 : 0 < d * (1 - u) := mul_pos hd (sub_pos.2 hu)
  refine div_lt_div_of_pos_left hd hA ?_
  linarith

theorem burden_iff {n K : ℝ} (ha : a < 1) : (1 - a) * n ≤ K ↔ n ≤ K / (1 - a) := by
  rw [le_div_iff₀ (sub_pos.2 ha), mul_comm]

theorem bystander_case : (1 / 2 : ℝ) ≤ 1 ∧ ¬ (1 / 2 + 1 * (3 / 4) : ℝ) ≤ 1 ∧ (1 / 2 + 0 * (3 / 4) : ℝ) ≤ 1 := by norm_num

end Rules

end Lex.CountedForce
