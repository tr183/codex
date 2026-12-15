import Lex.Basic

namespace Lex.LifeMoments

open Finset

variable {τ : Type*} [Fintype τ]

noncomputable def apMoment (φ : ℝ → ℝ) (H : ℝ) (d r : τ → ℝ) : ℝ := φ (∑ t, d t / H * r t)

noncomputable def rateForm (φ : ℝ → ℝ) (H : ℝ) (d r : τ → ℝ) : ℝ := ∑ t, d t / H * φ (r t)

noncomputable def total (d r : τ → ℝ) : ℝ := ∑ t, d t * r t

theorem apMoment_eq (φ : ℝ → ℝ) (H : ℝ) (d r : τ → ℝ) : apMoment φ H d r = φ (total d r / H) := by
  unfold apMoment total
  congr 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem ap_tie_unique (φ : ℝ → ℝ) {H : ℝ} (hH : H ≠ 0) (d : τ → ℝ) (hd : ∑ t, d t = H) (V : (τ → ℝ) → ℝ)
    (hK1 : ∀ r r', total d r = total d r' → V r = V r') (hK2 : ∀ c, V (fun _ => c) = φ c) (r : τ → ℝ) :
    V r = apMoment φ H d r := by
  rw [apMoment_eq]
  have ht : total d r = total d (fun _ => total d r / H) := by
    unfold total
    rw [← Finset.sum_mul, hd]
    field_simp
  rw [hK1 r _ ht, hK2]

noncomputable def refineD (d : τ → ℝ) (m : ℕ) : τ × Fin m → ℝ := fun p => d p.1 / m
def refineR (r : τ → ℝ) (m : ℕ) : τ × Fin m → ℝ := fun p => r p.1

theorem total_refine (d r : τ → ℝ) {m : ℕ} (hm : 0 < m) : total (refineD d m) (refineR r m) = total d r := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold total refineD refineR
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem apMoment_refine (φ : ℝ → ℝ) (H : ℝ) (d r : τ → ℝ) {m : ℕ} (hm : 0 < m) :
    apMoment φ H (refineD d m) (refineR r m) = apMoment φ H d r := by
  rw [apMoment_eq, apMoment_eq, total_refine d r hm]

theorem rateForm_refine (φ : ℝ → ℝ) (H : ℝ) (d r : τ → ℝ) {m : ℕ} (hm : 0 < m) :
    rateForm φ H (refineD d m) (refineR r m) = rateForm φ H d r := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold rateForm refineD refineR
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem chooser_comp_mul {φ : ℝ → ℝ} (hφ : Chooser φ) {a : ℝ} (ha : 0 < a) : Chooser fun x => φ (a * x) := by
  refine ⟨fun x y h => hφ.1 (mul_le_mul_of_nonneg_left h ha.le), convex_univ, fun x _ y _ α β hα hβ hαβ => ?_⟩
  have := hφ.2.2 (Set.mem_univ (a * x)) (Set.mem_univ (a * y)) hα hβ hαβ
  simp only [smul_eq_mul] at this ⊢
  rw [show a * (α * x + β * y) = α * (a * x) + β * (a * y) by ring]
  exact this

variable {β : Type*} [Fintype β]

theorem common_span_iff (c : β → ℝ) (Wa Wb : β → ℝ) {H : ℝ} (hH : 0 < H) :
    (∀ φ, Chooser φ → ∑ b, c b * φ (Wb b / H) ≤ ∑ b, c b * φ (Wa b / H)) ↔
      (∀ φ, Chooser φ → ∑ b, c b * φ (Wb b) ≤ ∑ b, c b * φ (Wa b)) := by
  have e1 : ∀ x, H * (x / H) = x := fun x => by field_simp
  have e2 : ∀ x, H⁻¹ * x = x / H := fun x => by ring
  constructor
  · intro h φ hφ
    have := h (fun x => φ (H * x)) (chooser_comp_mul hφ hH)
    simp only [e1] at this
    exact this
  · intro h φ hφ
    have := h (fun x => φ (H⁻¹ * x)) (chooser_comp_mul hφ (inv_pos.mpr hH))
    simp only [e2] at this
    exact this

theorem common_span_strict_iff (c : β → ℝ) (Wa Wb : β → ℝ) {H : ℝ} (hH : 0 < H) :
    (∃ φ, Chooser φ ∧ ∑ b, c b * φ (Wb b / H) < ∑ b, c b * φ (Wa b / H)) ↔
      (∃ φ, Chooser φ ∧ ∑ b, c b * φ (Wb b) < ∑ b, c b * φ (Wa b)) := by
  have e1 : ∀ x, H * (x / H) = x := fun x => by field_simp
  have e2 : ∀ x, H⁻¹ * x = x / H := fun x => by ring
  constructor
  · rintro ⟨φ, hφ, h⟩
    refine ⟨fun x => φ (H⁻¹ * x), chooser_comp_mul hφ (inv_pos.mpr hH), ?_⟩
    simp only [e2]
    exact h
  · rintro ⟨φ, hφ, h⟩
    refine ⟨fun x => φ (H * x), chooser_comp_mul hφ hH, ?_⟩
    simp only [e1]
    exact h

theorem own_span_differs :
    (∀ φ : ℝ → ℝ, apMoment φ 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) =
        apMoment φ 2 (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1)) ∧
      total (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) < total (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) := by
  refine ⟨fun φ => ?_, ?_⟩
  · simp [apMoment]
  · simp [total]

theorem rate_form_differs :
    (∀ φ, Chooser φ → φ (total (fun _ : Fin 2 => (1 : ℝ)) ![9 / 10, 9 / 10]) ≤
        φ (total (fun _ : Fin 2 => (1 : ℝ)) ![2, 0])) ∧
      id (total (fun _ : Fin 2 => (1 : ℝ)) ![9 / 10, 9 / 10]) < id (total (fun _ : Fin 2 => (1 : ℝ)) ![2, 0]) ∧
      rateForm (fun x => min x 1) 2 (fun _ : Fin 2 => (1 : ℝ)) ![2, 0] <
        rateForm (fun x => min x 1) 2 (fun _ : Fin 2 => (1 : ℝ)) ![9 / 10, 9 / 10] ∧
      rateForm id 2 (fun _ : Fin 2 => (1 : ℝ)) ![9 / 10, 9 / 10] < rateForm id 2 (fun _ : Fin 2 => (1 : ℝ)) ![2, 0] := by
  have t1 : total (fun _ : Fin 2 => (1 : ℝ)) ![9 / 10, 9 / 10] = 9 / 5 := by
    simp [total, Fin.sum_univ_two] <;> norm_num
  have t2 : total (fun _ : Fin 2 => (1 : ℝ)) ![2, 0] = 2 := by
    simp [total, Fin.sum_univ_two]
  refine ⟨fun φ hφ => ?_, ?_, ?_, ?_⟩
  · rw [t1, t2]; exact hφ.1 (by norm_num)
  · rw [t1, t2]; norm_num
  · simp [rateForm, Fin.sum_univ_two, min_def] <;> norm_num
  · simp [rateForm, Fin.sum_univ_two] <;> norm_num

theorem ap_agrees_life :
    ∀ φ, Chooser φ → apMoment φ 2 (fun _ : Fin 2 => (1 : ℝ)) ![9 / 10, 9 / 10] ≤
      apMoment φ 2 (fun _ : Fin 2 => (1 : ℝ)) ![2, 0] := by
  intro φ hφ
  simp only [apMoment, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact hφ.1 (by norm_num)

end Lex.LifeMoments
