import Lex.APGAssoc

open Finset Filter

namespace Lex
namespace APGAssocEight

def X : Fin 4 → Fin 8 → ℝ := fun r b =>
  if b = 0 then (if r.val % 2 = 0 then 8 else 1) else if b = 1 then (if r.val % 2 = 0 then 0 else 7) else 4

def Y : Fin 4 → Fin 8 → ℝ := fun r b =>
  if b = 0 then (if r.val < 2 then 6 else 2) else if b = 1 then (if r.val < 2 then 2 else 6) else 4

theorem same_total (r : Fin 4) : ∑ b, X r b = ∑ b, Y r b := by
  fin_cases r <;> simp [X, Y, Fin.sum_univ_eight] <;> norm_num

abbrev Pair := Fin 4 × Fin 4

def jOf (g : Pair) : Fin 4 := g.2 - g.1

noncomputable def P (Q : Fin 4 → Fin 4 → ℝ) (g : Pair) (r : Fin 4) : ℝ := Q (jOf g) r / 4

noncomputable def QA : Fin 4 → Fin 4 → ℝ := fun _ _ => 1 / 16

noncomputable def QB : Fin 4 → Fin 4 → ℝ := fun j r => if j.val / 2 = r.val / 2 then 1 / 8 else 0

noncomputable def QC : Fin 4 → Fin 4 → ℝ := fun j r => if j = r then 1 / 4 else 0

theorem sum_pair_j (F : Fin 4 → ℝ) : ∑ g : Pair, F (jOf g) = 4 * ∑ j, F j := by
  rw [Fintype.sum_prod_type]
  have : ∀ i : Fin 4, ∑ i' : Fin 4, F (i' - i) = ∑ j, F j := fun i =>
    Equiv.sum_comp (Equiv.subRight i) F
  simp only [jOf]
  rw [Fintype.sum_congr _ _ this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem QA_j (j : Fin 4) : ∑ r, QA j r = 1 / 4 := by simp [QA]; norm_num
theorem QB_j (j : Fin 4) : ∑ r, QB j r = 1 / 4 := by fin_cases j <;> simp [QB, Fin.sum_univ_four] <;> norm_num
theorem QC_j (j : Fin 4) : ∑ r, QC j r = 1 / 4 := by fin_cases j <;> simp [QC]

theorem QA_row (r : Fin 4) : ∑ j, QA j r = 1 / 4 := by simp [QA]; norm_num
theorem QB_row (r : Fin 4) : ∑ j, QB j r = 1 / 4 := by fin_cases r <;> simp [QB, Fin.sum_univ_four] <;> norm_num
theorem QC_row (r : Fin 4) : ∑ j, QC j r = 1 / 4 := by fin_cases r <;> simp [QC]

theorem pairChance {Q : Fin 4 → Fin 4 → ℝ} (hQ : ∀ j, ∑ r, Q j r = 1 / 4) (g : Pair) : ∑ r, P Q g r = 1 / 16 := by
  simp only [P]; rw [← sum_div, hQ]; norm_num

theorem bad_chance_L (Q : Fin 4 → Fin 4 → ℝ) (a r : Fin 4) :
    ∑ g : Pair, (if g.1 = a then P Q g r else 0) = (1 / 4) * ∑ g : Pair, P Q g r := by
  have hall : ∑ g : Pair, P Q g r = ∑ j, Q j r :=
    (sum_pair_j (fun j => Q j r / 4)).trans (by rw [← sum_div]; ring)
  rw [hall, Fintype.sum_prod_type, Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true, P, jOf]
  have := Equiv.sum_comp (Equiv.subRight a) (fun j => Q j r / 4)
  simp only [Equiv.subRight_apply] at this
  rw [this, ← sum_div]; ring

theorem bad_chance_R (Q : Fin 4 → Fin 4 → ℝ) (a r : Fin 4) :
    ∑ g : Pair, (if g.2 = a then P Q g r else 0) = (1 / 4) * ∑ g : Pair, P Q g r := by
  have hall : ∑ g : Pair, P Q g r = ∑ j, Q j r :=
    (sum_pair_j (fun j => Q j r / 4)).trans (by rw [← sum_div]; ring)
  rw [hall, Fintype.sum_prod_type, sum_comm, Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true, P, jOf]
  have := Equiv.sum_comp (Equiv.subLeft a) (fun j => Q j r / 4)
  simp only [Equiv.subLeft_apply] at this
  rw [this, ← sum_div]; ring

noncomputable def condMean (Q : Fin 4 → Fin 4 → ℝ) (Z : Fin 4 → Fin 8 → ℝ) (g : Pair) (b : Fin 8) : ℝ :=
  (∑ r, P Q g r * Z r b) / ∑ r, P Q g r

noncomputable def apgV (Q : Fin 4 → Fin 4 → ℝ) (Z : Fin 4 → Fin 8 → ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∑ g : Pair, ∑ b, (∑ r, P Q g r) * φ (condMean Q Z g b)

noncomputable def jTerm (Q : Fin 4 → Fin 4 → ℝ) (Z : Fin 4 → Fin 8 → ℝ) (φ : ℝ → ℝ) (j : Fin 4) : ℝ :=
  ∑ b, (∑ r, Q j r / 4) * φ ((∑ r, Q j r * Z r b) / ∑ r, Q j r)

theorem apgV_eq (Q : Fin 4 → Fin 4 → ℝ) (Z : Fin 4 → Fin 8 → ℝ) (φ : ℝ → ℝ) :
    apgV Q Z φ = ∑ j, ∑ b, (∑ r, Q j r) * φ ((∑ r, Q j r * Z r b) / ∑ r, Q j r) := by
  have h : ∀ g : Pair, ∑ b, (∑ r, P Q g r) * φ (condMean Q Z g b) =
      jTerm Q Z φ (jOf g) := by
    intro g
    unfold jTerm
    refine sum_congr rfl fun b _ => ?_
    simp only [condMean, P]
    congr 2
    rw [show (∑ r, Q (jOf g) r / 4 * Z r b) = (∑ r, Q (jOf g) r * Z r b) / 4 by
      rw [sum_div]; exact sum_congr rfl fun r _ => by ring, ← sum_div]
    exact div_div_div_cancel_right₀ (by norm_num) _ _
  rw [apgV, Fintype.sum_congr _ _ h, sum_pair_j (jTerm Q Z φ), mul_sum]
  unfold jTerm
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_div]; ring

theorem valA (Z : Fin 4 → Fin 8 → ℝ) (φ : ℝ → ℝ) :
    apgV QA Z φ = ∑ b, φ ((Z 0 b + Z 1 b + Z 2 b + Z 3 b) / 4) := by
  rw [apgV_eq]; simp only [QA, Fin.sum_univ_four]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  have : (1 / 16 * Z 0 b + 1 / 16 * Z 1 b + 1 / 16 * Z 2 b + 1 / 16 * Z 3 b) / (1 / 16 + 1 / 16 + 1 / 16 + 1 / 16) =
      (Z 0 b + Z 1 b + Z 2 b + Z 3 b) / 4 := by ring
  rw [this]; ring

theorem valB (Z : Fin 4 → Fin 8 → ℝ) (φ : ℝ → ℝ) :
    apgV QB Z φ = ∑ b, (φ ((Z 0 b + Z 1 b) / 2) / 2 + φ ((Z 2 b + Z 3 b) / 2) / 2) := by
  rw [apgV_eq]; simp only [QB, Fin.sum_univ_four]
  norm_num
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  have e1 : (1 / 8 * Z 0 b + 1 / 8 * Z 1 b) / (1 / 4 : ℝ) = (Z 0 b + Z 1 b) / 2 := by ring
  have e2 : (1 / 8 * Z 2 b + 1 / 8 * Z 3 b) / (1 / 4 : ℝ) = (Z 2 b + Z 3 b) / 2 := by ring
  rw [e1, e2]; ring

theorem valC (Z : Fin 4 → Fin 8 → ℝ) (φ : ℝ → ℝ) :
    apgV QC Z φ = ∑ b, (φ (Z 0 b) + φ (Z 1 b) + φ (Z 2 b) + φ (Z 3 b)) / 4 := by
  rw [apgV_eq]; simp only [QC, Fin.sum_univ_four]
  norm_num
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  ring

noncomputable def cap4 : ℝ → ℝ := fun x => min x 4

theorem modelA_reform :
    (∀ φ, Chooser φ → apgV QA X φ ≤ apgV QA Y φ) ∧ apgV QA X cap4 < apgV QA Y cap4 := by
  have hX : ∀ φ, apgV QA X φ = φ (9 / 2) + φ (7 / 2) + 6 * φ 4 := by
    intro φ; rw [valA]; simp [X, Fin.sum_univ_eight]; norm_num; ring
  have hY : ∀ φ, apgV QA Y φ = 8 * φ 4 := by
    intro φ; rw [valA]; simp [Y, Fin.sum_univ_eight]; norm_num; ring
  refine ⟨fun φ hφ => ?_, ?_⟩
  · rw [hX, hY]
    have := Chooser.two_point_spread hφ (a := 7 / 2) (b := 4) (c := 4) (d := 9 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    linarith
  · rw [hX, hY]; simp only [cap4]; norm_num

theorem modelB_incumbent :
    (∀ φ, Chooser φ → apgV QB Y φ ≤ apgV QB X φ) ∧ apgV QB Y cap4 < apgV QB X cap4 := by
  have hX : ∀ φ, apgV QB X φ = φ (9 / 2) + φ (7 / 2) + 6 * φ 4 := by
    intro φ; rw [valB]; simp [X, Fin.sum_univ_eight]; norm_num; ring
  have hY : ∀ φ, apgV QB Y φ = φ 6 + φ 2 + 6 * φ 4 := by
    intro φ; rw [valB]; simp [Y, Fin.sum_univ_eight]; ring
  refine ⟨fun φ hφ => ?_, ?_⟩
  · rw [hX, hY]
    have := Chooser.two_point_spread hφ (a := 2) (b := 7 / 2) (c := 9 / 2) (d := 6) (by norm_num) (by norm_num)
      (by norm_num)
    linarith
  · rw [hX, hY]; simp only [cap4]; norm_num

theorem modelC_reform :
    (∀ φ, Chooser φ → apgV QC X φ ≤ apgV QC Y φ) ∧ apgV QC X cap4 < apgV QC Y cap4 := by
  have hX : ∀ φ, apgV QC X φ = (φ 8 + φ 0 + φ 1 + φ 7) / 2 + 6 * φ 4 := by
    intro φ; rw [valC]; simp [X, Fin.sum_univ_eight]; ring
  have hY : ∀ φ, apgV QC Y φ = (φ 6 + φ 2) + 6 * φ 4 := by
    intro φ; rw [valC]; simp [Y, Fin.sum_univ_eight]; ring
  refine ⟨fun φ hφ => ?_, ?_⟩
  · rw [hX, hY]
    have h1 := Chooser.two_point_spread hφ (a := 0) (b := 2) (c := 6) (d := 8) (by norm_num) (by norm_num)
      (by norm_num)
    have h2 := Chooser.two_point_spread hφ (a := 1) (b := 2) (c := 6) (d := 7) (by norm_num) (by norm_num)
      (by norm_num)
    linarith
  · rw [hX, hY]; simp only [cap4]; norm_num

theorem util_ties : apgV QA X id = apgV QA Y id ∧ apgV QB X id = apgV QB Y id ∧ apgV QC X id = apgV QC Y id := by
  refine ⟨?_, ?_, ?_⟩
  · rw [valA, valA]; simp [X, Y, Fin.sum_univ_eight]; norm_num
  · rw [valB, valB]; simp [X, Y, Fin.sum_univ_eight]; norm_num
  · rw [valC, valC]; simp [X, Y, Fin.sum_univ_eight]; norm_num

theorem modelB_reveals_reform (g : Pair) (r : Fin 4) (hr : QB (jOf g) r ≠ 0) (b : Fin 8) :
    condMean QB Y g b = Y r b := by
  have hj : (jOf g).val / 2 = r.val / 2 := by
    by_contra h; exact hr (by simp [QB, h])
  simp only [condMean, P, QB, Fin.sum_univ_four]
  generalize jOf g = j at hj
  fin_cases j <;> fin_cases r <;> simp_all <;> fin_cases b <;> simp [Y] <;> norm_num

theorem modelB_pools_incumbent (g : Pair) (b : Fin 8) :
    condMean QB X g b = (X 0 b + X 1 b + X 2 b + X 3 b) / 4 := by
  simp only [condMean, P, QB, Fin.sum_univ_four]
  generalize jOf g = j
  fin_cases j <;> fin_cases b <;> simp [X] <;> norm_num

theorem crosswise_not_necessary :
    ∃ φ, Chooser φ ∧ (1 / 2 : ℝ) * φ 0 + 1 / 2 * φ 2 < φ (1 / 2 * 0 + 1 / 2 * 2) :=
  ⟨fun x => min x 1, chooser_min 1, by norm_num⟩

end APGAssocEight

namespace Contract

variable {W : World} {C : Contract W}

theorem prefersAPG_iff_crosswise_of_revealing {cap : W.Being → Prop} {l l' : C.Law}
    (hrev : C.apgProfile cap (C.welfare l) = C.welfare l)
    (hpool : C.apgProfile cap (C.welfare l') = C.pooled (C.welfare l')) :
    C.PrefersAPG cap l l' ↔
      ∀ᶠ T in atTop, ∀ φ, Chooser φ → C.valueP T φ (C.pooled (C.welfare l')) ≤ C.value T φ l := by
  unfold PrefersAPG valueAPG
  rw [hrev, hpool]
  rfl

end Contract
end Lex
