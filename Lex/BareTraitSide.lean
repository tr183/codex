import Lex.TraitExchange
import Lex.BareExchange
import Lex.SmallTable

namespace Lex.BareTraitSide

open Finset Contract TraitThreshold

theorem drop_mono {φ : ℝ → ℝ} (hφ : Chooser φ) (w : ℝ) {L L' : ℝ} (h : L ≤ L') : drop φ w L ≤ drop φ w L' := by
  unfold drop; linarith [hφ.1 (show w - L' ≤ w - L by linarith)]

variable (P : Population)

theorem targeting_le_draw (hw : P.T.w = P.N.w) (hp : P.T.p ≤ P.N.p) (hd : P.T.d ≤ P.N.d) (hH : P.T.H ≤ P.N.H) (hc : P.N.c ≤ P.T.c) :
    ∀ φ : ℝ → ℝ, Chooser φ → P.targeting φ ≤ P.blindDraw φ := fun φ hφ => by
  have e := P.targeting_sub_draw φ
  have h1 : P.T.gain φ ≤ P.N.gain φ := by
    unfold Case.gain
    rw [hw]
    exact mul_le_mul (mul_le_mul hp hd P.T.d_nonneg P.N.p_nonneg) (drop_mono hφ _ hH) (drop_nonneg hφ _ P.T.H_nonneg) P.N.pd_nonneg
  have h2 : P.N.wrong φ ≤ P.T.wrong φ := by
    unfold Case.wrong
    rw [hw]
    exact mul_le_mul (by linarith) (drop_mono hφ _ hc) (drop_nonneg hφ _ P.N.c_nonneg) P.T.one_sub_p_nonneg
  have h3 : 0 ≤ P.τ * (1 - P.τ) := mul_nonneg P.τ_pos.le (by linarith [P.τ_lt_one])
  nlinarith

theorem targeting_le_mixture (hw : P.T.w = P.N.w) (hp : P.T.p ≤ P.N.p) (hd : P.T.d ≤ P.N.d) (hH : P.T.H ≤ P.N.H) (hc : P.N.c ≤ P.T.c) :
    ∀ φ : ℝ → ℝ, Chooser φ → P.targeting φ ≤ max (P.blindAll φ) (P.blindNone φ) := fun φ hφ =>
  (targeting_le_draw P hw hp hd hH hc φ hφ).trans (P.draw_le_max φ)

theorem of_no_information (h : P.NoInformation) :
    P.T.w = P.N.w ∧ P.T.p ≤ P.N.p ∧ P.T.d ≤ P.N.d ∧ P.T.H ≤ P.N.H ∧ P.N.c ≤ P.T.c := by
  rw [show P.T = P.N from h]; exact ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

section Counted

variable {W : World} {C : Contract W} {G : Finset W.Being} {lT lB : C.Law} {A B : C.State → W.Being → Prop} {w H c : ℝ}

theorem step_le {φ : ℝ → ℝ} (hφ : Chooser φ) {x y a b : ℝ} (hxy : x ≤ y) (hb : 0 ≤ b) (hab : b ≤ a) : φ (y + b) - φ y ≤ φ (x + a) - φ x := by
  have h1 := Chooser.two_point_spread hφ (a := x) (b := x + b) (c := y) (d := y + b) (by linarith) hxy (by linarith)
  have h2 : φ (x + b) ≤ φ (x + a) := hφ.1 (by linarith)
  linarith

open Classical in

noncomputable def weightOf (C : Contract W) (G : Finset W.Being) (A : C.State → W.Being → Prop) : ℝ :=
  ∑ i ∈ C.states ×ˢ G with A i.1 i.2, C.prob i.1 * C.chance i.2

open Classical in

theorem measure_rejected (hH : 0 ≤ H) (hc : 0 < c) (hHc : H ≤ c)
    (hgain : ∀ s, ∀ b ∈ G, C.welfare lB s b < C.welfare lT s b → A s b ∧ w - H ≤ C.welfare lB s b ∧ C.welfare lT s b ≤ C.welfare lB s b + H)
    (hB : ∀ s, ∀ b ∈ G, B s b → C.welfare lT s b + c ≤ C.welfare lB s b ∧ C.welfare lB s b ≤ w)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lB s b)
    (hcount : H * weightOf C G A < c * weightOf C G B) : C.Superior lB lT ∧ (lB ∈ C.feasible → ¬ C.Justified lT) := by
  have key : ∀ φ, Chooser φ → ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * (φ (C.welfare lT i.1 i.2) - φ (C.welfare lB i.1 i.2)) ≤
      weightOf C G A * drop φ w H - weightOf C G B * drop φ w c := fun φ hφ => by
    have hA0 := drop_nonneg hφ w hH
    unfold weightOf
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hiG := (Finset.mem_product.1 hi).2
    have hw : 0 < C.prob i.1 * C.chance i.2 := C.weight_pos i.1 i.2
    have h1 : φ (C.welfare lT i.1 i.2) - φ (C.welfare lB i.1 i.2) ≤ (if A i.1 i.2 then drop φ w H else 0) - if B i.1 i.2 then drop φ w c else 0 := by
      by_cases hb : B i.1 i.2
      · obtain ⟨h1, h2⟩ := hB i.1 i.2 hiG hb
        have h3 := step_le hφ (x := C.welfare lT i.1 i.2) (y := w - c) (a := C.welfare lB i.1 i.2 - C.welfare lT i.1 i.2) (b := c) (by linarith) hc.le (by linarith)
        rw [show w - c + c = w by ring, show C.welfare lT i.1 i.2 + (C.welfare lB i.1 i.2 - C.welfare lT i.1 i.2) = C.welfare lB i.1 i.2 by ring] at h3
        rw [ite_eq_left hb]
        have : 0 ≤ if A i.1 i.2 then drop φ w H else 0 := by split_ifs <;> [exact hA0; exact le_rfl]
        unfold drop at *
        linarith
      · rw [ite_eq_right hb, sub_zero]
        by_cases hg : C.welfare lB i.1 i.2 < C.welfare lT i.1 i.2
        · obtain ⟨ha, h1, h2⟩ := hgain i.1 i.2 hiG hg
          have h3 := step_le hφ (x := w - H) (y := C.welfare lB i.1 i.2) (a := H) (b := C.welfare lT i.1 i.2 - C.welfare lB i.1 i.2) h1 (by linarith) (by linarith)
          rw [show w - H + H = w by ring, show C.welfare lB i.1 i.2 + (C.welfare lT i.1 i.2 - C.welfare lB i.1 i.2) = C.welfare lT i.1 i.2 by ring] at h3
          rw [ite_eq_left ha]
          exact h3
        · have h1 : φ (C.welfare lT i.1 i.2) ≤ φ (C.welfare lB i.1 i.2) := hφ.1 (not_lt.1 hg)
          have : 0 ≤ if A i.1 i.2 then drop φ w H else 0 := by split_ifs <;> [exact hA0; exact le_rfl]
          linarith
    calc C.prob i.1 * C.chance i.2 * (φ (C.welfare lT i.1 i.2) - φ (C.welfare lB i.1 i.2))
        ≤ C.prob i.1 * C.chance i.2 * ((if A i.1 i.2 then drop φ w H else 0) - if B i.1 i.2 then drop φ w c else 0) := mul_le_mul_of_nonneg_left h1 hw.le
      _ = _ := by split_ifs <;> ring
  have hA : 0 ≤ weightOf C G A := Finset.sum_nonneg fun i _ => (C.weight_pos i.1 i.2).le
  have hsplit : ∀ φ : ℝ → ℝ, ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * (φ (C.welfare lT i.1 i.2) - φ (C.welfare lB i.1 i.2)) =
      ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * φ (C.welfare lT i.1 i.2) - ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * φ (C.welfare lB i.1 i.2) := fun φ => by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have hs : C.Superior lB lT := BareExchange.superior_of_table hout (by
    refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · have h1 := key φ hφ
      rw [hsplit φ] at h1
      have hcD := drop_nonneg hφ w hc.le
      have h2 : c * drop φ w H ≤ H * drop φ w c := by
        rcases hH.eq_or_lt with h0 | h0
        · rw [← h0, drop_zero]; simp
        · exact chord hφ w hH hc hHc
      have h3 : c * (weightOf C G A * drop φ w H) ≤ c * (weightOf C G B * drop φ w c) := by
        have := mul_le_mul_of_nonneg_left h2 hA
        have := mul_le_mul_of_nonneg_right hcount.le hcD
        nlinarith
      have h4 := le_of_mul_le_mul_left h3 hc
      show ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * φ (C.welfare lT i.1 i.2) ≤ ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * φ (C.welfare lB i.1 i.2)
      linarith
    · have h1 := key id chooser_id
      rw [hsplit id, drop_id, drop_id] at h1
      show ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * id (C.welfare lT i.1 i.2) < ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * id (C.welfare lB i.1 i.2)
      nlinarith)
  exact ⟨hs, fun hf => not_justified_of_superior hf hs⟩

theorem measure_fails_freedom {compt : C.State → W.Being → Prop} {lL : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free lT b x) (hl : ExactLift C lT b x lL)
    (hf : lL ∈ C.feasible) (hH : 0 ≤ H) (hc : 0 < c) (hHc : H ≤ c)
    (hgain : ∀ s, ∀ b ∈ G, C.welfare lL s b < C.welfare lT s b → A s b ∧ w - H ≤ C.welfare lL s b ∧ C.welfare lT s b ≤ C.welfare lL s b + H)
    (hB : ∀ s, ∀ b ∈ G, B s b → C.welfare lT s b + c ≤ C.welfare lL s b ∧ C.welfare lL s b ≤ w)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lL s b) (hcount : H * weightOf C G A < c * weightOf C G B) : ¬ FreedomTest C compt lT := fun hF =>
  PairModels.freedom_fail hx hl hf ((measure_rejected hH hc hHc hgain hB hout hcount).1.1.mono fun _ hT => hT id chooser_id) hF

open SmallTable

noncomputable def stops (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if l then (if (b = 1 ∨ b = 2) ∧ s ≠ 2 then 8 else 9) else (if b = 4 ∧ s = 2 then 8 else 9)

theorem numbers : (mk stops).Superior false true := by
  classical
  refine (measure_rejected (C := mk stops) (G := (univ : Finset (Fin 5))) (lT := true) (lB := false) (A := fun s b => b = (4 : Fin 5) ∧ s = (2 : Fin 3))
    (B := fun s b => (b = (1 : Fin 5) ∨ b = (2 : Fin 5)) ∧ s ≠ (2 : Fin 3)) (w := 9) (H := 1) (c := 1) zero_le_one one_pos le_rfl ?_ ?_
    (fun s b hb => absurd (Finset.mem_univ _) hb) ?_).1
  · intro s b _ h
    have h' : stops false s b < stops true s b := h
    show (b = (4 : Fin 5) ∧ s = (2 : Fin 3)) ∧ (9 : ℝ) - 1 ≤ stops false s b ∧ stops true s b ≤ stops false s b + 1
    change Fin 3 at s; change Fin 5 at b
    fin_cases s <;> fin_cases b <;> first | (exfalso; norm_num [stops] at h'; done) | norm_num [stops]
  · intro s b _ h
    show stops true s b + 1 ≤ stops false s b ∧ stops false s b ≤ 9
    change Fin 3 at s; change Fin 5 at b
    fin_cases s <;> fin_cases b <;> first | (exfalso; revert h; decide) | norm_num [stops]
  · have hw : ∀ A : Fin 3 → Fin 5 → Prop, weightOf (mk stops) (univ : Finset (Fin 5)) A = ∑ s : Fin 3, ∑ b : Fin 5, if A s b then (1 : ℝ) else 0 := fun A => by
      unfold weightOf
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · show (1 : ℝ) * 1 = 1
        norm_num
      · rfl
    rw [hw, hw]
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    norm_num

end Counted

end Lex.BareTraitSide

#print axioms Lex.BareTraitSide.targeting_le_draw
#print axioms Lex.BareTraitSide.targeting_le_mixture
#print axioms Lex.BareTraitSide.of_no_information
#print axioms Lex.BareTraitSide.measure_rejected
#print axioms Lex.BareTraitSide.measure_fails_freedom
#print axioms Lex.BareTraitSide.numbers
