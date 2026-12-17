import Lex.CoreAPG

open Finset Filter

namespace Lex
namespace APGAssoc

abbrev St := Fin 4 × Bool

noncomputable def apgV (φ : ℝ → ℝ) (w : St → Fin 4 → ℝ) : ℝ :=
  ∑ g : Fin 4, ∑ b : Fin 4, (1 / 4 : ℝ) * φ ((w (g, true) b + w (g, false) b) / 2)

noncomputable def exPost (φ : ℝ → ℝ) (w : St → Fin 4 → ℝ) : ℝ :=
  ∑ s : St, ∑ b : Fin 4, (1 / 8 : ℝ) * φ (w s b)

noncomputable def lotIndep : St → Fin 4 → ℝ := fun s _ => if s.2 then 5 / 2 else 0

noncomputable def lotReveal : St → Fin 4 → ℝ := fun s _ => if s.1.val < 2 then 0 else 5 / 2

def sure : St → Fin 4 → ℝ := fun _ _ => 1

theorem bad_chance (a : Fin 4) : ∑ s : St, (if s.1 = a then (1 / 8 : ℝ) else 0) = 1 / 4 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  fin_cases a <;> simp [Fin.sum_univ_four] <;> norm_num

theorem same_marginals (b : Fin 4) (h : ℝ → ℝ) :
    ∑ s : St, (1 / 8 : ℝ) * h (lotIndep s b) = ∑ s : St, (1 / 8 : ℝ) * h (lotReveal s b) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.sum_univ_four, lotIndep, lotReveal]
  norm_num
  ring

theorem exPost_eq (φ : ℝ → ℝ) : exPost φ lotIndep = exPost φ lotReveal := by
  unfold exPost
  rw [sum_comm, sum_comm (s := (Finset.univ : Finset St))]
  exact sum_congr rfl fun b _ => same_marginals b φ

theorem indep_lottery_preferred :
    (∀ φ, Chooser φ → apgV φ sure ≤ apgV φ lotIndep) ∧ apgV id sure < apgV id lotIndep := by
  have e : ∀ φ : ℝ → ℝ, apgV φ lotIndep = 4 * φ (5 / 4) := by
    intro φ
    simp only [apgV, lotIndep, ite_true, Bool.false_eq_true, ite_false, Fin.sum_univ_four]
    norm_num
    ring
  have e1 : ∀ φ : ℝ → ℝ, apgV φ sure = 4 * φ 1 := by
    intro φ
    simp only [apgV, sure, Fin.sum_univ_four]
    norm_num
    ring
  refine ⟨fun φ hφ => ?_, ?_⟩
  · rw [e, e1]
    have := hφ.1 (show (1 : ℝ) ≤ 5 / 4 by norm_num)
    linarith
  · rw [e, e1]; norm_num

theorem revealing_lottery_splits :
    apgV id sure < apgV id lotReveal ∧
      apgV (fun x => min x 1) lotReveal < apgV (fun x => min x 1) sure := by
  have e : ∀ φ : ℝ → ℝ, apgV φ lotReveal = 2 * φ 0 + 2 * φ (5 / 2) := by
    intro φ
    simp only [apgV, lotReveal, Fin.sum_univ_four]
    norm_num
    ring
  have e1 : ∀ φ : ℝ → ℝ, apgV φ sure = 4 * φ 1 := by
    intro φ
    simp only [apgV, sure, Fin.sum_univ_four]
    norm_num
    ring
  rw [e, e, e1, e1]
  norm_num

end APGAssoc

namespace Contract

open Classical

variable {W : World} {C : Contract W}

noncomputable def pooled (C : Contract W) (w : C.State → W.Being → ℝ) : C.State → W.Being → ℝ :=
  fun _ b => ∑ s ∈ C.states, C.prob s * w s b

theorem sum_prob_apgProfile (cap : W.Being → Prop) (w : C.State → W.Being → ℝ) (b : W.Being) :
    ∑ s ∈ C.states, C.prob s * C.apgProfile cap w s b = ∑ s ∈ C.states, C.prob s * w s b := by
  unfold apgProfile
  by_cases hb : cap b
  · simp only [hb, ite_true, conductPart_eq]
    exact tower (fun x => w x b)
  · simp only [hb, ite_false]

theorem valueAPG_le_pooled (hP : ∑ s ∈ C.states, C.prob s = 1) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (cap : W.Being → Prop) (T : ℕ) (l : C.Law) :
    C.valueAPG cap T φ l ≤ C.valueP T φ (C.pooled (C.welfare l)) := by
  unfold valueAPG
  rw [valueP_eq_beings, valueP_eq_beings]
  refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  have hJ := hφ.2.le_map_sum (t := C.states) (w := C.prob) (p := fun s => C.apgProfile cap (C.welfare l) s b)
    (fun i _ => (C.prob_pos i).le) hP (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  rw [sum_prob_apgProfile] at hJ
  have hR : ∑ s ∈ C.states, C.prob s * φ (C.pooled (C.welfare l) s b) =
      φ (∑ s ∈ C.states, C.prob s * C.welfare l s b) := by
    unfold pooled
    rw [← sum_mul, hP, one_mul]
  rw [hR]
  exact hJ

theorem prefersAPG_of_crosswise (hP : ∑ s ∈ C.states, C.prob s = 1) {l l' : C.Law}
    (h : ∀ᶠ T in atTop, ∀ φ, Chooser φ → C.valueP T φ (C.pooled (C.welfare l')) ≤ C.value T φ l)
    (cap : W.Being → Prop) : C.PrefersAPG cap l l' :=
  h.mono fun T hT φ hφ =>
    (valueAPG_le_pooled hP hφ cap T l').trans ((hT φ hφ).trans (value_le_valueAPG hφ cap T l))

end Contract
end Lex
