import Lex.CoreAPG

namespace Lex.AveragedSureLevel

open Contract Filter

variable {W : World} {C : Contract W} {cap cap' : W.Being → Prop} {l l' : C.Law}

theorem valueAPG_le_of_sub (hsub : ∀ b, cap' b → cap b) {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) (l : C.Law) :
    C.valueAPG cap' T φ l ≤ C.valueAPG cap T φ l := by
  rw [valueAPG, valueAPG, valueP_eq_beings, valueP_eq_beings]
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  unfold apgProfile
  by_cases h' : cap' b
  · simp only [h', hsub b h', ite_true, le_refl]
  · by_cases h : cap b
    · simp only [h', h, ite_true, ite_false]; exact sum_le_sum_conductPart hφ _ b
    · simp only [h', h, ite_false, le_refl]

theorem valueAPG_eq_of_sure (hsub : ∀ b, cap' b → cap b)
    (hs : ∀ b, cap b → ¬ cap' b → ∀ s s', C.conduct s = C.conduct s' → C.welfare l s b = C.welfare l s' b)
    (T : ℕ) (φ : ℝ → ℝ) : C.valueAPG cap' T φ l = C.valueAPG cap T φ l := by
  have e : C.apgProfile cap' (C.welfare l) = C.apgProfile cap (C.welfare l) := by
    funext s b
    unfold apgProfile
    by_cases h' : cap' b
    · simp only [h', hsub b h', ite_true]
    · by_cases h : cap b
      · simp only [h', h, ite_true, ite_false]; exact (conductPart_of_const (hs b h h') s).symm
      · simp only [h', h, ite_false]
  rw [valueAPG, valueAPG, e]

theorem prefersAPG_of_sure (hsub : ∀ b, cap' b → cap b)
    (hs : ∀ b, cap b → ¬ cap' b → ∀ s s', C.conduct s = C.conduct s' → C.welfare l s b = C.welfare l s' b)
    (h : C.PrefersAPG cap l l') : C.PrefersAPG cap' l l' :=
  h.mono fun T hT φ hφ => by
    rw [valueAPG_eq_of_sure hsub hs]
    exact (valueAPG_le_of_sub hsub hφ T l').trans (hT φ hφ)

theorem superiorAPG_of_sure (hsub : ∀ b, cap' b → cap b)
    (hs : ∀ b, cap b → ¬ cap' b → ∀ s s', C.conduct s = C.conduct s' → C.welfare l s b = C.welfare l s' b)
    (h : C.SuperiorAPG cap l l') : C.SuperiorAPG cap' l l' := by
  obtain ⟨hp, φ, hφ, hlt⟩ := h
  refine ⟨prefersAPG_of_sure hsub hs hp, φ, hφ, hlt.mono fun T hT => ?_⟩
  rw [valueAPG_eq_of_sure hsub hs]
  exact (valueAPG_le_of_sub hsub hφ T l').trans_lt hT

end Lex.AveragedSureLevel
