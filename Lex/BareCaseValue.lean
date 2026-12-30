import Lex.BareAtLeast

namespace Lex.BareCaseValue

open Contract Finset Filter BareAtLeast

variable {W : World} {C : Contract W} {l l' : C.Law} {u v : C.State → W.Being → ℝ}

theorem value_mono {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) (h : ∀ s b, u s b ≤ v s b) : valueP C T φ u ≤ valueP C T φ v :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hφ.1 (h s b)) (Contract.weight_pos s b).le

theorem gain_ge (hu : ∀ s b, u s b ≤ C.welfare l' s b) (hv : ∀ s b, C.welfare l s b ≤ v s b) (T : ℕ) :
    netGain (pair C l' l u v) (true : Bool) (false : Bool) T ≤ netGain C l' l T := by
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos s b).le
  show u s b - v s b ≤ C.welfare l' s b - C.welfare l s b
  linarith [hu s b, hv s b]

theorem gain_le (hu : ∀ s b, C.welfare l' s b ≤ u s b) (hv : ∀ s b, v s b ≤ C.welfare l s b) (T : ℕ) :
    netGain C l' l T ≤ netGain (pair C l' l u v) (true : Bool) (false : Bool) T := by
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos s b).le
  show C.welfare l' s b - C.welfare l s b ≤ u s b - v s b
  linarith [hu s b, hv s b]

theorem util_decided {T : ℕ} {K R : (D : Contract W) → D.Law → D.Law → Prop}
    (hK : ∀ D a b, K D a b → (D.value T id b < D.value T id a ↔ R D a b)) :
    (∀ u v : C.State → W.Being → ℝ, K (pair C l' l u v) (true : Bool) (false : Bool) →
      R (pair C l' l u v) (true : Bool) (false : Bool) → (∀ s b, u s b ≤ C.welfare l' s b) →
      (∀ s b, C.welfare l s b ≤ v s b) → C.value T id l < C.value T id l') ∧
    ∀ u v : C.State → W.Being → ℝ, K (pair C l' l u v) (true : Bool) (false : Bool) →
      ¬ R (pair C l' l u v) (true : Bool) (false : Bool) → (∀ s b, C.welfare l' s b ≤ u s b) →
      (∀ s b, v s b ≤ C.welfare l s b) → C.value T id l' ≤ C.value T id l := by
  refine ⟨fun u v hc hR hu hv => ?_, fun u v hc hR hu hv => ?_⟩
  · have h : valueP C T id v < valueP C T id u := (hK _ _ _ hc).2 hR
    exact ((value_mono chooser_id T hv).trans_lt h).trans_le (value_mono chooser_id T hu)
  · have h : ¬ valueP C T id v < valueP C T id u := fun h => hR ((hK _ _ _ hc).1 h)
    exact ((value_mono chooser_id T hu).trans (not_lt.1 h)).trans (value_mono chooser_id T hv)

theorem util_of_case {K : (D : Contract W) → D.Law → D.Law → Prop}
    (hK : ∀ D a b, K D a b → ∀ᶠ T in atTop, D.value T id b < D.value T id a)
    (hc : K (pair C l' l u v) (true : Bool) (false : Bool)) (hu : ∀ s b, u s b ≤ C.welfare l' s b)
    (hv : ∀ s b, C.welfare l s b ≤ v s b) : ∀ᶠ T in atTop, C.value T id l < C.value T id l' :=
  (hK _ _ _ hc).mono fun T h => by
    have h' : valueP C T id v < valueP C T id u := h
    exact ((value_mono chooser_id T hv).trans_lt h').trans_le (value_mono chooser_id T hu)

example (T : ℕ) (d : Fin 3 → Fin 5 → ℝ) (hd : ∀ s b, d s b ≤ BareAtLeast.w true s b) :
    netGain (pair (SmallTable.mk BareAtLeast.w) true false d (BareAtLeast.w false)) (true : Bool) (false : Bool) T ≤
      netGain (SmallTable.mk BareAtLeast.w) true false T :=
  gain_ge hd (fun _ _ => le_rfl) T

example {C : Contract W} [hs : Nonempty C.State] {l l' : C.Law} {b₀ : W.Being} (h0 : ∀ s, C.welfare l s b₀ + 4 ≤ C.welfare l' s b₀)
    (ho : ∀ s b, C.welfare l s b ≤ C.welfare l' s b) {T : ℕ} (hT : W.gen b₀ ≤ T) : C.value T id l < C.value T id l' := by
  classical
  refine (util_decided (T := T) (K := fun D a b => Nonempty D.State ∧ ∃ g : ℝ, ∀ s x, D.welfare a s x = D.welfare b s x + if x = b₀ then g else 0)
    (R := fun D a b => ∃ s, D.welfare b s b₀ < D.welfare a s b₀) ?_).1 (fun s x => C.welfare l s x + if x = b₀ then 4 else 0)
    (C.welfare l) ⟨hs, 4, fun _ _ => rfl⟩ ?_ ?_ fun _ _ => le_rfl
  · rintro D a b ⟨⟨s₀⟩, g, hg⟩
    have e : D.value T id a - D.value T id b = (∑ s ∈ D.states, D.prob s) * (D.chance b₀ * g) := by
      unfold Contract.value
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem b₀ (W.mem_upto.2 hT)]
      · simp only [id]; rw [hg]; simp; ring
      · intro x _ hx; simp only [id]; rw [hg, ite_eq_right hx]; ring
    have hZ : 0 < ∑ s ∈ D.states, D.prob s := Finset.sum_pos (fun s _ => D.prob_pos s) ⟨s₀, D.mem_states s₀⟩
    have hc := D.chance_pos b₀
    constructor
    · intro h
      have h1 : 0 < (∑ s ∈ D.states, D.prob s) * (D.chance b₀ * g) := by rw [← e]; linarith
      have h2 : 0 < g := by
        by_contra h3
        exact absurd h1 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hZ.le (mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 h3))))
      exact ⟨s₀, by rw [hg]; simpa using h2⟩
    · rintro ⟨s, h⟩
      have h2 : 0 < g := by rw [hg] at h; simpa using h
      have := mul_pos hZ (mul_pos hc h2)
      rw [← e] at this; linarith
  · obtain ⟨s₀⟩ := hs
    exact ⟨s₀, by show C.welfare l s₀ b₀ < C.welfare l s₀ b₀ + (if b₀ = b₀ then (4 : ℝ) else 0); simp⟩
  · intro s x
    show C.welfare l s x + (if x = b₀ then (4 : ℝ) else 0) ≤ C.welfare l' s x
    split_ifs with h
    · subst h; exact h0 s
    · simpa using ho s x

end Lex.BareCaseValue

#print axioms Lex.BareCaseValue.value_mono
#print axioms Lex.BareCaseValue.gain_ge
#print axioms Lex.BareCaseValue.gain_le
#print axioms Lex.BareCaseValue.util_decided
#print axioms Lex.BareCaseValue.util_of_case
