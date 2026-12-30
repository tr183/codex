import Lex.BareVerdicts
import Lex.Evidence

namespace Lex.BareProof

open Finset Contract Filter BareAnyTwo BareReform

section Rule

variable {W : World} {C : Contract W} {E : Type} [DecidableEq E] {ev : C.State → E} {law : Finset E → C.Law}
  {x y : C.State → W.Being → ℝ} {S : Finset W.Being}

noncomputable def worth (C : Contract W) (ev : C.State → E) (S : Finset W.Being) (x y : C.State → W.Being → ℝ)
    (φ : ℝ → ℝ) (e : E) : ℝ :=
  ∑ s ∈ C.states, if ev s = e then ∑ b ∈ S, C.prob s * C.chance b * (φ (x s b) - φ (y s b)) else 0

theorem rule_value (hw : ∀ r s b, C.welfare (law r) s b = if ev s ∈ r then x s b else y s b)
    (ho : ∀ s b, b ∉ S → x s b = y s b) (φ : ℝ → ℝ) (r : Finset E) :
    ∀ᶠ T in atTop, valueP C T φ (C.welfare (law r)) - valueP C T φ y = ∑ e ∈ r, worth C ev S x y φ e := by
  have ho' : ∀ s b, b ∉ S → C.welfare (law r) s b = y s b := fun s b hb => by
    rw [hw]; split_ifs
    · exact ho s b hb
    · rfl
  filter_upwards [valueP_sub (C := C) ho' φ] with T hT
  rw [hT]
  simp only [worth, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := r)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq r (ev s) fun _ => ∑ b ∈ S, C.prob s * C.chance b * (φ (x s b) - φ (y s b))]
  split_ifs with h
  · exact Finset.sum_congr rfl fun b _ => by rw [hw, ite_eq_left h]; ring
  · exact Finset.sum_eq_zero fun b _ => by rw [hw, ite_eq_right h]; ring

theorem rule_le_iff (hw : ∀ r s b, C.welfare (law r) s b = if ev s ∈ r then x s b else y s b)
    (ho : ∀ s b, b ∉ S → x s b = y s b) (φ : ℝ → ℝ) (r r' : Finset E) :
    (∀ᶠ T in atTop, C.value T φ (law r) ≤ C.value T φ (law r')) ↔
      ∑ e ∈ r, worth C ev S x y φ e ≤ ∑ e ∈ r', worth C ev S x y φ e := by
  have h := (rule_value hw ho φ r).and (rule_value hw ho φ r')
  constructor
  · intro h1
    obtain ⟨T, ⟨a, b⟩, c⟩ := (h.and h1).exists
    change valueP C T φ _ ≤ valueP C T φ _ at c
    linarith
  · intro h1
    filter_upwards [h] with T ⟨a, b⟩
    change valueP C T φ _ ≤ valueP C T φ _
    linarith

theorem rule_lt_iff (hw : ∀ r s b, C.welfare (law r) s b = if ev s ∈ r then x s b else y s b)
    (ho : ∀ s b, b ∉ S → x s b = y s b) (φ : ℝ → ℝ) (r r' : Finset E) :
    (∀ᶠ T in atTop, C.value T φ (law r) < C.value T φ (law r')) ↔
      ∑ e ∈ r, worth C ev S x y φ e < ∑ e ∈ r', worth C ev S x y φ e := by
  have h := (rule_value hw ho φ r).and (rule_value hw ho φ r')
  constructor
  · intro h1
    obtain ⟨T, ⟨a, b⟩, c⟩ := (h.and h1).exists
    change valueP C T φ _ < valueP C T φ _ at c
    linarith
  · intro h1
    filter_upwards [h] with T ⟨a, b⟩
    change valueP C T φ _ < valueP C T φ _
    linarith

variable [Fintype E]

theorem best_iff (hw : ∀ r s b, C.welfare (law r) s b = if ev s ∈ r then x s b else y s b)
    (ho : ∀ s b, b ∉ S → x s b = y s b) (φ : ℝ → ℝ) (r : Finset E) :
    (∀ r', ∀ᶠ T in atTop, C.value T φ (law r') ≤ C.value T φ (law r)) ↔
      (∀ e, 0 < worth C ev S x y φ e → e ∈ r) ∧ ∀ e, worth C ev S x y φ e < 0 → e ∉ r := by
  simp only [rule_le_iff hw ho]
  exact DueProcess.optimal_iff _ r

noncomputable def own (C : Contract W) (ev : C.State → E) (S : Finset W.Being) (x y : C.State → W.Being → ℝ)
    (φ : ℝ → ℝ) : Finset E := univ.filter fun e => 0 < worth C ev S x y φ e

theorem hiding_weak {E' : Type} [DecidableEq E'] (hw : ∀ r s b, C.welfare (law r) s b = if ev s ∈ r then x s b else y s b)
    (ho : ∀ s b, b ∉ S → x s b = y s b) (φ : ℝ → ℝ) (g : E → E') (r' : Finset E') :
    ∀ᶠ T in atTop, C.value T φ (law (Evidence.coarse g r')) ≤ C.value T φ (law (own C ev S x y φ)) :=
  (rule_le_iff hw ho φ _ _).2 (DueProcess.sum_le_sum_pos _ _)

theorem hiding_strict {E' : Type} [DecidableEq E'] (hw : ∀ r s b, C.welfare (law r) s b = if ev s ∈ r then x s b else y s b)
    (ho : ∀ s b, b ∉ S → x s b = y s b) (φ : ℝ → ℝ) {g : E → E'} {e₁ e₂ : E} (hg : g e₁ = g e₂)
    (h₁ : 0 < worth C ev S x y φ e₁) (h₂ : worth C ev S x y φ e₂ < 0) (r' : Finset E') :
    ∀ᶠ T in atTop, C.value T φ (law (Evidence.coarse g r')) < C.value T φ (law (own C ev S x y φ)) := by
  refine (rule_lt_iff hw ho φ _ _).2 (DueProcess.sum_lt_sum_pos _ _ ?_)
  by_cases h : g e₂ ∈ r'
  · exact Or.inl ⟨e₂, mem_filter.2 ⟨mem_univ _, h⟩, h₂⟩
  · exact Or.inr ⟨e₁, fun hm => h (hg ▸ (mem_filter.1 hm).2), h₁⟩

theorem hiding_helps_only {E' : Type} [DecidableEq E']
    (hw : ∀ r s b, C.welfare (law r) s b = if ev s ∈ r then x s b else y s b)
    (ho : ∀ s b, b ∉ S → x s b = y s b) (φ : ℝ → ℝ) {rF : Finset E} {g : E → E'} {r' : Finset E'}
    (h : ∀ᶠ T in atTop, C.value T φ (law rF) < C.value T φ (law (Evidence.coarse g r'))) :
    (∃ e, 0 < worth C ev S x y φ e ∧ e ∉ rF) ∨ ∃ e, worth C ev S x y φ e < 0 ∧ e ∈ rF := by
  by_contra hc
  have hopt := (best_iff hw ho φ rF).2
    ⟨fun e he => by_contra fun h' => hc (Or.inl ⟨e, he, h'⟩), fun e he h' => hc (Or.inr ⟨e, he, h'⟩)⟩
  obtain ⟨n, h1, h2⟩ := ((hopt (Evidence.coarse g r')).and h).exists
  linarith

omit [Fintype E] in

theorem striking_helps (hw : ∀ r s b, C.welfare (law r) s b = if ev s ∈ r then x s b else y s b)
    (ho : ∀ s b, b ∉ S → x s b = y s b) (φ : ℝ → ℝ) {rF D : Finset E} (hD : D ⊆ rF) (hne : D.Nonempty)
    (hneg : ∀ e ∈ D, worth C ev S x y φ e < 0) :
    ∀ᶠ T in atTop, C.value T φ (law rF) < C.value T φ (law (rF \ D)) := by
  rw [rule_lt_iff hw ho]
  have hs := sum_sdiff hD (f := worth C ev S x y φ)
  have h0 := sum_lt_sum_of_nonempty hne hneg
  rw [sum_const_zero] at h0
  linarith

end Rule

section Rows

variable {E : Type} [DecidableEq E] [Fintype E]

theorem report_split (f₁ f₂ : E → ℝ) {e : E} (h₁ : 0 < f₁ e) (h₂ : f₂ e < 0) (r : Finset E) :
    ∑ i ∈ r, f₁ i < ∑ i ∈ univ.filter (fun i => 0 < f₁ i), f₁ i ∨
      ∑ i ∈ r, f₂ i < ∑ i ∈ univ.filter (fun i => 0 < f₂ i), f₂ i := by
  by_cases he : e ∈ r
  · exact Or.inr (DueProcess.sum_lt_sum_pos _ r (Or.inl ⟨e, he, h₂⟩))
  · exact Or.inl (DueProcess.sum_lt_sum_pos _ r (Or.inr ⟨e, he, h₁⟩))

omit [DecidableEq E] in

theorem report_robust (f₁ f₂ : E → ℝ) (h : univ.filter (fun i => 0 < f₁ i) = univ.filter fun i => 0 < f₂ i) (r : Finset E) :
    ∑ i ∈ r, f₁ i ≤ ∑ i ∈ univ.filter (fun i => 0 < f₁ i), f₁ i ∧
      ∑ i ∈ r, f₂ i ≤ ∑ i ∈ univ.filter (fun i => 0 < f₁ i), f₂ i := by
  classical
  exact ⟨DueProcess.sum_le_sum_pos _ r, h ▸ DueProcess.sum_le_sum_pos _ r⟩

variable (α β : E → ℝ)

noncomputable def margin (r : Finset E) : ℝ := ∑ e ∈ r, (α e - β e)

noncomputable def likely (κ : ℝ) : Finset E := univ.filter fun e => κ * β e < α e

omit [DecidableEq E] [Fintype E] in

theorem margin_sum (f : E → ℝ) (δ : ℝ) (r : Finset E) :
    ∑ e ∈ r, f e + δ * margin α β r = ∑ e ∈ r, (f e + δ * (α e - β e)) := by
  rw [margin, mul_sum, sum_add_distrib]

omit [DecidableEq E] in

theorem margin_best (f : E → ℝ) (δ : ℝ) (r : Finset E) :
    ∑ e ∈ r, f e + δ * margin α β r ≤ ∑ e ∈ univ.filter (fun e => 0 < f e + δ * (α e - β e)), f e +
      δ * margin α β (univ.filter fun e => 0 < f e + δ * (α e - β e)) := by
  classical
  rw [margin_sum, margin_sum]
  exact DueProcess.sum_le_sum_pos _ r

omit [DecidableEq E] in

theorem margin_large (f : E → ℝ) {e : E} (he : β e < α e) :
    ∃ δ₀, ∀ δ, δ₀ < δ → e ∈ univ.filter fun e => 0 < f e + δ * (α e - β e) := by
  have hk : 0 < α e - β e := by linarith
  refine ⟨-f e / (α e - β e), fun δ hδ => mem_filter.2 ⟨mem_univ e, ?_⟩⟩
  rw [div_lt_iff₀ hk] at hδ
  linarith

variable {α β}

omit [DecidableEq E] in

theorem likely_anti (hβ : ∀ e, 0 ≤ β e) {κ₁ κ₀ : ℝ} (h : κ₁ ≤ κ₀) : likely α β κ₀ ⊆ likely α β κ₁ := fun e he =>
  mem_filter.2 ⟨mem_univ e, lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (hβ e)) (mem_filter.1 he).2⟩

omit [DecidableEq E] in

theorem likely_raises (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e) {κ₁ κ₀ : ℝ} (h : κ₁ ≤ κ₀) :
    ∑ e ∈ likely α β κ₀, α e ≤ ∑ e ∈ likely α β κ₁, α e ∧ ∑ e ∈ likely α β κ₀, β e ≤ ∑ e ∈ likely α β κ₁, β e :=
  ⟨sum_le_sum_of_subset_of_nonneg (likely_anti hβ h) fun e _ _ => hα e,
    sum_le_sum_of_subset_of_nonneg (likely_anti hβ h) fun e _ _ => hβ e⟩

omit [DecidableEq E] in

theorem margin_le_likely (r : Finset E) : margin α β r ≤ margin α β (likely α β 1) := by
  classical
  have := DueProcess.sum_le_sum_pos (fun e => α e - β e) r
  have e1 : (univ.filter fun e => 0 < α e - β e) = likely α β 1 := by
    ext e
    simp [likely, sub_pos]
  rwa [e1] at this

theorem likely_margin (hβ : ∀ e, 0 ≤ β e) {κ₁ κ₀ : ℝ} (h : κ₁ ≤ κ₀) (h1 : κ₀ ≤ 1) :
    margin α β (likely α β κ₁) ≤ margin α β (likely α β κ₀) := by
  unfold margin
  rw [← sum_sdiff (likely_anti hβ h)]
  have : ∑ e ∈ likely α β κ₁ \ likely α β κ₀, (α e - β e) ≤ 0 := sum_nonpos fun e he => by
    have hn : ¬ κ₀ * β e < α e := fun h' => (mem_sdiff.1 he).2 (mem_filter.2 ⟨mem_univ e, h'⟩)
    have := mul_le_mul_of_nonneg_right h1 (hβ e)
    linarith [not_lt.1 hn]
  linarith

end Rows

theorem half_lt_floor_iff {pen harm : ℝ} (hh : 0 < harm) : 1 / 2 < pen / harm ↔ harm < 2 * pen := by
  rw [div_lt_div_iff₀ two_pos hh]
  constructor <;> intro h <;> linarith

theorem blackstone {pen harm : ℝ} (hh : 0 < harm) : pen / harm = 10 / 11 ↔ 10 * harm = 11 * pen := by
  rw [div_eq_div_iff hh.ne' (by norm_num)]
  constructor <;> intro h <;> linarith

theorem ratio_floor {t g i G I : ℝ} (ht : t < 1) (hi : 0 < i) (hG : 0 < G) (hI : 0 < I) (h : t * (g + i) ≤ g) :
    t / (1 - t) * (I / G) ≤ (g / G) / (i / I) := by
  have h1 : 0 < 1 - t := by linarith
  rw [div_mul_div_comm, div_div_div_eq, div_le_div_iff₀ (mul_pos h1 hG) (mul_pos hG hi)]
  have := mul_le_mul_of_nonneg_left (show t * i ≤ (1 - t) * g by linarith) (mul_pos hI hG).le
  nlinarith

theorem worth_favors_guilt {c₁ c₂ g i G I : ℝ} (h2 : 0 < c₂) (hI : 0 < I) (hi : 0 ≤ i) (hp : c₂ * G ≤ c₁ * I)
    (h : 0 < c₂ * g - c₁ * i) : i * G < g * I := by
  have h3 := mul_pos hI h
  have h4 := mul_le_mul_of_nonneg_left hp hi
  by_contra hc
  push Not at hc
  have := mul_le_mul_of_nonneg_left hc h2.le
  linarith

theorem standard_with_deterrence {c₁ c₂ δ g i G I : ℝ} (h2 : 0 < c₂) (hδ : 0 ≤ δ) (hG : 0 < G) (hI : 0 < I)
    (hi : 0 ≤ i) (hp : c₂ * G ≤ c₁ * I) :
    (0 < c₂ * g - c₁ * i → 0 < c₂ * g - c₁ * i + δ * (g / G - i / I)) ∧
      (0 < c₂ * g - c₁ * i + δ * (g / G - i / I) → i * G < g * I) := by
  constructor
  · intro h
    have h3 := worth_favors_guilt h2 hI hi hp h
    have h4 : 0 < g / G - i / I := by rw [sub_pos, div_lt_div_iff₀ hI hG]; exact h3
    have := mul_nonneg hδ h4.le
    linarith
  · intro h
    by_contra hc
    have h4 : g / G - i / I ≤ 0 := by rw [sub_nonpos, div_le_div_iff₀ hG hI]; exact not_lt.1 hc
    have := mul_nonpos_of_nonneg_of_nonpos hδ h4
    exact hc (worth_favors_guilt h2 hI hi hp (by linarith))

theorem margin_scale {m a b : ℝ} : (0 ≤ m → a ≤ b → a * m ≤ b * m) ∧ (0 < m → a < 1 → a * m < m) :=
  ⟨fun h h' => mul_le_mul_of_nonneg_right h' h, fun h h' => by nlinarith⟩

theorem graver_iff {wA pen wV harm : ℝ} (hp : 0 < pen) (hh : 0 < harm) :
    (∀ m, pen * (min wV m - min (wV - harm) m) ≤ harm * (min wA m - min (wA - pen) m)) ↔
      wA ≤ wV ∧ wA - pen ≤ wV - harm := by
  constructor
  · intro h
    have key : wA - pen ≤ wV - harm := by
      by_contra hc
      push Not at hc
      have := h (wA - pen)
      rw [min_eq_right (by linarith : wA - pen ≤ wA), min_self, sub_self, mul_zero, min_eq_left hc.le] at this
      have h2 : wV - harm < min wV (wA - pen) := lt_min (by linarith) hc
      nlinarith
    refine ⟨?_, key⟩
    by_contra hc
    push Not at hc
    have := h wV
    rw [min_self, min_eq_left (by linarith : wV - harm ≤ wV), min_eq_right hc.le,
      min_eq_left (by linarith : wA - pen ≤ wV)] at this
    nlinarith
  · rintro ⟨h1, h2⟩ m
    rcases le_total m (wA - pen) with a | a
    · rw [min_eq_right (by linarith : m ≤ wV), min_eq_right (by linarith : m ≤ wV - harm),
        min_eq_right (by linarith : m ≤ wA), min_eq_right a]
      simp
    rcases le_total m (wV - harm) with b | b
    · rw [min_eq_right (by linarith : m ≤ wV), min_eq_right b, sub_self, mul_zero, min_eq_left a]
      exact mul_nonneg hh.le (sub_nonneg.2 (le_min (by linarith) a))
    rcases le_total wA m with c | c
    · rw [min_eq_left c, min_eq_left a, min_eq_left b]
      have := min_le_left wV m
      nlinarith
    · rw [min_eq_right c, min_eq_left a, min_eq_left b]
      have := min_eq_right (by linarith : m ≤ wV)
      rw [this]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) hp.le, mul_nonneg (sub_nonneg.2 c) hp.le, mul_nonneg (sub_nonneg.2 c) hh.le,
        mul_nonneg (sub_nonneg.2 h2) hp.le, mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 a)]

example : margin (![1/2, 3/10, 2/10] : Fin 3 → ℝ) ![1/10, 3/10, 6/10] {0} = 2 / 5 ∧
    ∀ r, margin (![1/2, 3/10, 2/10] : Fin 3 → ℝ) ![1/10, 3/10, 6/10] r ≤
      margin ![1/2, 3/10, 2/10] ![1/10, 3/10, 6/10] (likely ![1/2, 3/10, 2/10] ![1/10, 3/10, 6/10] 1) :=
  ⟨by norm_num [margin], fun r => margin_le_likely r⟩

example : (81 : ℝ) ≤ (81/1000 / (1/10)) / (9/1000 / (9/10)) := by
  have := ratio_floor (t := 9/10) (g := 81/1000) (i := 9/1000) (G := 1/10) (I := 9/10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢

end Lex.BareProof
