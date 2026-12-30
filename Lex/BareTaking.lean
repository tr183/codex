import Lex.BareRepay

namespace Lex.BareTaking

open Finset Contract BareRepay

variable {W : World} {C : Contract W} {l l' : C.Law} {P R : Finset W.Being} {g h r : C.State → W.Being → ℝ} {lam : ℝ}

noncomputable def due (P R : Finset W.Being) (lam : ℝ) (g r : C.State → W.Being → ℝ) (s : C.State) (b : W.Being) : ℝ :=
  lam * (∑ c ∈ R, r s c) * (g s b / ∑ c ∈ P, g s c)

theorem sum_due {s : C.State} (hpos : 0 < ∑ c ∈ P, g s c) : ∑ b ∈ P, due P R lam g r s b = lam * ∑ c ∈ R, r s c := by
  unfold due
  rw [← Finset.mul_sum, ← Finset.sum_div, div_self hpos.ne', mul_one]

theorem bar_is_better (hP : ∀ s, ∀ b ∈ P, C.welfare l s b = C.welfare l' s b + g s b - due P R lam g r s b)
    (hR : ∀ s, ∀ b ∈ R, C.welfare l s b = C.welfare l' s b - h s b + r s b) (ho : ∀ s b, b ∉ P → b ∉ R → C.welfare l s b = C.welfare l' s b)
    (hg : ∀ s, ∀ b ∈ P, 0 ≤ g s b) (hr : ∀ s, ∀ b ∈ R, r s b ≤ h s b)
    (hworth : ∀ s, ∑ c ∈ P, g s c ≤ lam * ∑ c ∈ R, r s c) :
    (∀ s b, C.welfare l s b ≤ C.welfare l' s b) ∧ ((∃ s, 0 < ∑ c ∈ P, g s c ∧ ∑ c ∈ P, g s c < lam * ∑ c ∈ R, r s c) → C.Superior l' l ∧
      (l' ∈ C.feasible → ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l)) := by
  have hle : ∀ s b, C.welfare l s b ≤ C.welfare l' s b := fun s b => by
    by_cases hb : b ∈ P
    · have h1 : g s b ≤ due P R lam g r s b := by
        unfold due
        rcases (Finset.sum_nonneg (hg s)).eq_or_lt with h0 | h0
        · rw [(Finset.sum_eq_zero_iff_of_nonneg (hg s)).1 h0.symm b hb]; simp
        · rw [← mul_div_assoc, le_div_iff₀ h0, mul_comm]
          exact mul_le_mul_of_nonneg_right (hworth s) (hg s b hb)
      rw [hP s b hb]; linarith
    · by_cases hb' : b ∈ R
      · rw [hR s b hb']; linarith [hr s b hb']
      · exact (ho s b hb hb').le
  refine ⟨hle, fun ⟨s₀, hG, hs₀⟩ => ?_⟩
  obtain ⟨b₀, hb₀, h0⟩ : ∃ b ∈ P, g s₀ b < due P R lam g r s₀ b := by
    refine Finset.exists_lt_of_sum_lt ?_
    rw [sum_due hG]; exact hs₀
  have hlt : C.welfare l s₀ b₀ < C.welfare l' s₀ b₀ := by rw [hP s₀ b₀ hb₀]; linarith
  have hmean : C.expWelfare l b₀ < C.expWelfare l' b₀ := Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hle s b₀) (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left hlt (C.prob_pos s₀)⟩
  exact ⟨superior_of_expect (fun φ hφ b => Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hle s b)) (C.prob_pos s).le) ⟨b₀, hmean⟩,
    fun hf => not_justified_of_levels hf (fun b => Or.inl fun s => hle s b) ⟨b₀, hmean⟩⟩

theorem taking_is_better (hP : ∀ s, ∀ b ∈ P, C.welfare l s b = C.welfare l' s b + g s b - due P R lam g r s b)
    (hR : ∀ s, ∀ b ∈ R, C.welfare l s b = C.welfare l' s b - h s b + r s b) (ho : ∀ s b, b ∉ P → b ∉ R → C.welfare l s b = C.welfare l' s b)
    (hg : ∀ s, ∀ b ∈ P, 0 ≤ g s b) (hr : ∀ s, ∀ b ∈ R, r s b = h s b)
    (hworth : ∀ s, lam * ∑ c ∈ R, r s c ≤ ∑ c ∈ P, g s c) (hs : ∃ s, 0 < ∑ c ∈ P, g s c ∧ lam * ∑ c ∈ R, r s c < ∑ c ∈ P, g s c) :
    C.Superior l l' ∧ (l ∈ C.feasible → ¬ C.Justified l' ∧ ∀ cap, ¬ C.JustifiedAPG cap l') := by
  have hle : ∀ s b, C.welfare l' s b ≤ C.welfare l s b := fun s b => by
    by_cases hb : b ∈ P
    · have h1 : due P R lam g r s b ≤ g s b := by
        unfold due
        rcases (Finset.sum_nonneg (hg s)).eq_or_lt with h0 | h0
        · rw [(Finset.sum_eq_zero_iff_of_nonneg (hg s)).1 h0.symm b hb]; simp
        · rw [← mul_div_assoc, div_le_iff₀ h0, mul_comm (g s b)]
          exact mul_le_mul_of_nonneg_right (hworth s) (hg s b hb)
      rw [hP s b hb]; linarith
    · by_cases hb' : b ∈ R
      · rw [hR s b hb']; linarith [hr s b hb']
      · exact (ho s b hb hb').ge
  obtain ⟨s₀, hG, hs₀⟩ := hs
  obtain ⟨b₀, hb₀, h0⟩ : ∃ b ∈ P, due P R lam g r s₀ b < g s₀ b := by
    refine Finset.exists_lt_of_sum_lt ?_
    rw [sum_due hG]; exact hs₀
  have hlt : C.welfare l' s₀ b₀ < C.welfare l s₀ b₀ := by rw [hP s₀ b₀ hb₀]; linarith
  have hmean : C.expWelfare l' b₀ < C.expWelfare l b₀ := Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hle s b₀) (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left hlt (C.prob_pos s₀)⟩
  exact ⟨superior_of_expect (fun φ hφ b => Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hle s b)) (C.prob_pos s).le) ⟨b₀, hmean⟩,
    fun hf => not_justified_of_levels hf (fun b => Or.inl fun s => hle s b) ⟨b₀, hmean⟩⟩

section Numbers

open SmallTable

noncomputable def gain (s : Fin 3) (b : Fin 5) : ℝ := if b = 0 then (if s = 0 then 4 else 6) else if b = 1 then 2 else 0

noncomputable def tab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ := if l then 50 + gain s b - (if b = 0 ∨ b = 1 then 9 * (gain s b / (if s = 0 then 6 else 8)) else 0) else 50

example : ¬ (mk tab).Justified true := by
  have hS : ∀ s : Fin 3, ∑ c ∈ ({0, 1} : Finset (Fin 5)), gain s c = if s = 0 then 6 else 8 := fun s => by
    rw [Finset.sum_pair (by decide)]; fin_cases s <;> norm_num [gain]
  refine (((bar_is_better (C := mk tab) (l := true) (l' := false) (P := ({0, 1} : Finset (Fin 5))) (R := ({2} : Finset (Fin 5))) (g := gain) (h := fun _ _ => 6) (r := fun _ _ => 6) (lam := 3 / 2)
    (fun s b hb => ?_) (fun s b hb => ?_) (fun s b hb hb' => ?_) (fun s b _ => ?_) (fun _ _ _ => le_rfl) fun s => ?_).2 ⟨(0 : Fin 3), ?_, ?_⟩).2 trivial).1
  · show tab true s b = tab false s b + gain s b - _
    unfold due
    rw [hS, Finset.sum_singleton]
    rw [Finset.mem_insert, Finset.mem_singleton] at hb
    simp only [tab, hb, ite_true]; norm_num
  · rw [Finset.mem_singleton] at hb; subst hb
    show tab true s 2 = tab false s 2 - 6 + 6
    simp [tab, gain]
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    show tab true s b = tab false s b
    simp [tab, gain, hb.1, hb.2]
  · unfold gain; split_ifs <;> norm_num
  · rw [hS, Finset.sum_singleton]; split_ifs <;> norm_num
  · rw [hS]; norm_num
  · rw [hS, Finset.sum_singleton]; norm_num

end Numbers

end Lex.BareTaking

#print axioms Lex.BareTaking.bar_is_better
#print axioms Lex.BareTaking.taking_is_better
