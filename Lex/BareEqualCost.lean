import Lex.BareExposure

namespace Lex.BareEqualCost

open Finset Contract Filter Classical Concentration BareExposure

variable {W : World} {C : Contract W} {l l' : C.Law} {X X' : C.State → W.Being → Prop} {g w g' w' : ℝ}

theorem line_le {φ : ℝ → ℝ} (hφ : Chooser φ) {a b x : ℝ} (hab : a < b) (h1 : a ≤ x) (h2 : x ≤ b) :
    φ a + (φ b - φ a) / (b - a) * (x - a) ≤ φ x := by
  have h0 : 0 < b - a := sub_pos.2 hab
  have hc := hφ.2.2 (Set.mem_univ a) (Set.mem_univ b) (div_nonneg (sub_nonneg.2 h2) h0.le) (div_nonneg (sub_nonneg.2 h1) h0.le)
    (by rw [← add_div, div_eq_one_iff_eq h0.ne']; ring)
  simp only [smul_eq_mul] at hc
  have e1 : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by field_simp [h0.ne']; ring
  rw [e1] at hc
  refine le_trans (le_of_eq ?_) hc
  field_simp [h0.ne']; ring

theorem value_split (hl' : Two l' X' g' w') (hlt : w' < g') (φ : ℝ → ℝ) (T : ℕ) :
    C.value T φ l - C.value T φ l' = ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b *
        (φ (C.welfare l s b) - (φ w' + (φ g' - φ w') / (g' - w') * (C.welfare l s b - w'))) +
      (φ g' - φ w') / (g' - w') * (C.value T id l - C.value T id l') := by
  unfold Contract.value
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : φ (C.welfare l' s b) = φ w' + (φ g' - φ w') / (g' - w') * (C.welfare l' s b - w') := by
    rw [hl' s b]
    split_ifs
    · simp
    · rw [div_mul_cancel₀ _ (sub_pos.2 hlt).ne']; ring
  rw [e]; simp only [id]; ring

theorem superior_of_between (hl' : Two l' X' g' w') (hr : ∀ s b, w' ≤ C.welfare l s b ∧ C.welfare l s b ≤ g')
    (hmid : ∃ s b, w' < C.welfare l s b ∧ C.welfare l s b < g') (h : ∀ᶠ T in atTop, C.value T id l' ≤ C.value T id l) : C.Superior l l' := by
  obtain ⟨s₀, b₀, h1, h2⟩ := hmid
  have hlt : w' < g' := h1.trans h2
  have hslope : ∀ φ, Chooser φ → 0 ≤ (φ g' - φ w') / (g' - w') := fun φ hφ => div_nonneg (sub_nonneg.2 (hφ.1 hlt.le)) (sub_pos.2 hlt).le
  have hterm : ∀ φ, Chooser φ → ∀ s b, 0 ≤ C.prob s * C.chance b *
      (φ (C.welfare l s b) - (φ w' + (φ g' - φ w') / (g' - w') * (C.welfare l s b - w'))) := fun φ hφ s b =>
    mul_nonneg (Contract.weight_pos s b).le (sub_nonneg.2 (line_le hφ hlt (hr s b).1 (hr s b).2))
  refine ⟨h.mono fun T hT φ hφ => ?_, fun x => min x (C.welfare l s₀ b₀), chooser_min _, ?_⟩
  · have e := value_split (l := l) hl' hlt φ T
    have a1 := Finset.sum_nonneg fun s (_ : s ∈ C.states) => Finset.sum_nonneg fun b (_ : b ∈ W.upto T) => hterm φ hφ s b
    have a2 := mul_nonneg (hslope φ hφ) (sub_nonneg.2 hT)
    linarith
  · filter_upwards [h, eventually_ge_atTop (W.gen b₀)] with T hT hT₀
    have hφ := chooser_min (C.welfare l s₀ b₀)
    have e := value_split (l := l) hl' hlt (fun x => min x (C.welfare l s₀ b₀)) T
    have a2 := mul_nonneg (hslope _ hφ) (sub_nonneg.2 hT)
    have a1 : 0 < ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (min (C.welfare l s b) (C.welfare l s₀ b₀) -
        (min w' (C.welfare l s₀ b₀) + (min g' (C.welfare l s₀ b₀) - min w' (C.welfare l s₀ b₀)) / (g' - w') * (C.welfare l s b - w'))) := by
      refine Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun b _ => hterm _ hφ s b) ⟨s₀, C.mem_states s₀,
        Finset.sum_pos' (fun b _ => hterm _ hφ s₀ b) ⟨b₀, W.mem_upto.2 hT₀, mul_pos (Contract.weight_pos s₀ b₀) ?_⟩⟩
      rw [min_self, min_eq_left h1.le, min_eq_right h2.le]
      have h3 : (C.welfare l s₀ b₀ - w') / (g' - w') * (C.welfare l s₀ b₀ - w') < 1 * (C.welfare l s₀ b₀ - w') :=
        mul_lt_mul_of_pos_right ((div_lt_one (sub_pos.2 hlt)).2 (by linarith)) (sub_pos.2 h1)
      linarith
    beta_reduce at e
    linarith

theorem total_le (hl : Two l X g w) (hl' : Two l' X' g' w') (hS : Nonempty C.State)
    (h : ∀ᶠ T in atTop, g' - mean C X' T * (g' - w') ≤ g - mean C X T * (g - w)) : ∀ᶠ T in atTop, C.value T id l' ≤ C.value T id l := by
  filter_upwards [h, wt_pos hS] with T hT hw
  rw [value_two hl hw, value_two hl' hw]
  refine mul_le_mul_of_nonneg_left ?_ hw.le
  simp only [lv, id]
  linarith

theorem safer_or_equal (hl : Two l X g w) (hl' : Two l' X' g' w') (hS : Nonempty C.State) (hg : w' ≤ g ∧ g ≤ g') (hw : w' ≤ w ∧ w ≤ g')
    (hmid : ∃ s b, w' < C.welfare l s b ∧ C.welfare l s b < g')
    (h : ∀ᶠ T in atTop, (g' - g) + mean C X T * (g - w) ≤ mean C X' T * (g' - w')) : C.Superior l l' ∧ (l ∈ C.feasible → ¬ C.Justified l') := by
  have hs : C.Superior l l' := by
    refine superior_of_between hl' (fun s b => ?_) hmid (total_le hl hl' hS (h.mono fun T hT => by linarith))
    rw [hl s b]
    split_ifs
    · exact hw
    · exact hg
  exact ⟨hs, fun hf hj => hj.2 l hf hs⟩

theorem refund_superior {v c H q : ℝ} (hl' : Two l' X' (v - c) (v - c - H)) (hl : Two l X (v - q) (v - H)) (hc : 0 < c) (hcH : c < H) (hcq : c ≤ q) (hqH : q ≤ c + H)
    (hstruck : ∃ s b, X s b) (h : ∀ᶠ T in atTop, (1 - mean C X T) * q + mean C X T * H ≤ c + mean C X' T * H) :
    C.Superior l l' ∧ (l ∈ C.feasible → ¬ C.Justified l') := by
  obtain ⟨s, b, hs⟩ := hstruck
  refine safer_or_equal hl hl' ⟨s⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨s, b, ?_⟩ (h.mono fun T hT => ?_)
  · rw [hl s b, ite_eq_left hs]; constructor <;> linarith
  · have e1 : v - q - (v - H) = H - q := by ring
    have e2 : v - c - (v - c - H) = H := by ring
    rw [e1, e2]; linarith

theorem refund_same_harm {v c H q : ℝ} (hl' : Two l' X (v - c) (v - c - H)) (hl : Two l X (v - q) (v - H)) (hc : 0 < c) (hcH : c < H) (hcq : c ≤ q) (hqH : q ≤ c + H)
    (hstruck : ∃ s b, X s b) (h : ∀ᶠ T in atTop, (1 - mean C X T) * q ≤ c) : C.Superior l l' ∧ (l ∈ C.feasible → ¬ C.Justified l') :=
  refund_superior hl' hl hc hcH hcq hqH hstruck (h.mono fun T hT => by linarith)

theorem sure_superior_iff {v H c : ℝ} (hL : Two l' X v (v - H)) (hK : ∀ s b, C.welfare l s b = v - c) (hS : Nonempty C.State) (hc : 0 < c) (hcH : c < H) :
    C.Superior l l' ↔ ∀ᶠ T in atTop, c ≤ mean C X T * H := by
  refine ⟨fun h => (sure_iff hL hK hS).1 h.1, fun h => ?_⟩
  obtain ⟨s⟩ := hS
  obtain ⟨b, -⟩ := C.some_bad s
  refine superior_of_between hL (fun s b => ?_) ⟨s, b, ?_⟩ ((sure_iff hL hK ⟨s⟩).2 h |>.mono fun T hT => hT id chooser_id)
  · rw [hK]; constructor <;> linarith
  · rw [hK]; constructor <;> linarith

theorem exists_spared {T : ℕ} (hw : 0 < wt C T) (h : mean C X T < 1) : ∃ s b, ¬ X s b := by
  by_contra hn
  push Not at hn
  refine absurd h (not_lt.2 (le_of_eq ?_))
  have e : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (if X s b then (1 : ℝ) else 0) = wt C T :=
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by rw [ite_eq_left (hn s b), mul_one]
  unfold mean
  rw [e, div_self hw.ne']

theorem second_check_iff {v c H : ℝ} (hl' : Two l' X' v (v - H)) (hl : Two l X (v - c) (v - H)) (hS : Nonempty C.State) (hc : 0 ≤ c) (hcH : c < H)
    (hless : ∀ᶠ T in atTop, mean C X T < mean C X' T) :
    C.Superior l l' ↔ ∀ᶠ T in atTop, (1 - mean C X T) * c ≤ (mean C X' T - mean C X T) * H := by
  have e1 : v - c - (v - H) = H - c := by ring
  have e2 : v - (v - H) = H := by ring
  constructor
  · intro h
    filter_upwards [h.1, wt_pos hS] with T hT hw
    have := hT id chooser_id
    rw [value_two hl hw, value_two hl' hw] at this
    have := le_of_mul_le_mul_left this hw
    simp only [lv, id] at this
    linarith
  · intro h
    rcases hc.eq_or_lt with h0 | h0
    · subst h0
      refine safer_superior hl hl' hS ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (hless.mono fun T hT => ?_)
      rw [e1, e2]; linarith [mul_lt_mul_of_pos_right hT hcH]
    · obtain ⟨T, h1, h2⟩ := (hless.and (wt_pos hS)).exists
      obtain ⟨s, b, hs⟩ := exists_spared h2 (h1.trans_le (mean_mem h2).2)
      refine (safer_or_equal hl hl' hS ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨s, b, ?_⟩ (h.mono fun T hT => ?_)).1
      · rw [hl s b, ite_eq_right hs]; constructor <;> linarith
      · rw [e1, e2]; linarith

section Numbers

open SmallTable

noncomputable def tab (l : Fin 4) (s : Fin 3) (b : Fin 5) : ℝ :=
  if l = 0 then (if hit s b then 32 else 92) else if l = 1 then (if hit s b then 40 else 90) else if l = 2 then (if hit s b then 40 else 100) else 88

theorem mean_hit (T : ℕ) : mean (mk tab) hit T = 1 / 5 := mean_tab T

example : (mk tab).Superior (1 : Fin 4) (0 : Fin 4) := by
  refine (refund_same_harm (C := mk tab) (X := hit) (v := 100) (c := 8) (H := 60) (q := 10) (fun s b => ?_) (fun s b => ?_) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨(0 : Fin 3), (0 : Fin 5), Or.inl ⟨rfl, rfl⟩⟩ (Eventually.of_forall fun T => ?_)).1
  · show tab 0 s b = _
    simp only [tab, ite_true]; norm_num
  · show tab 1 s b = _
    simp [tab]; norm_num
  · rw [mean_hit]; norm_num

def rare (s : Fin 3) (b : Fin 5) : Prop := b = 0 ∧ s = 0

noncomputable def two (l : Fin 2) (s : Fin 3) (b : Fin 5) : ℝ := if l = 0 then (if hit s b then 30 else 100) else if rare s b then 30 else 90

theorem mean_rare (T : ℕ) : mean (mk two) rare T = 1 / 15 := by
  have h1 : BareExposure.wt (mk two) T = 15 := by
    unfold BareExposure.wt
    rw [Checks.TwoOffices.upto_eq T]
    show ∑ _s : Fin 3, ∑ _b : Fin 5, (1 : ℝ) * 1 = 15
    norm_num
  unfold mean
  rw [h1, Checks.TwoOffices.upto_eq T]
  refine congrArg (· / 15) (?_ : ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * (if rare s b then (1 : ℝ) else 0) = 1)
  rw [Fin.sum_univ_three]
  simp [rare]

example : (mk two).Superior (1 : Fin 2) (0 : Fin 2) := by
  refine (second_check_iff (C := mk two) (X := rare) (X' := hit) (v := 100) (c := 10) (H := 70) (fun s b => ?_) (fun s b => ?_) ⟨(0 : Fin 3)⟩ (by norm_num) (by norm_num)
    (Eventually.of_forall fun T => ?_)).2 (Eventually.of_forall fun T => ?_)
  · show two 0 s b = _
    simp only [two, ite_true]; norm_num
  · show two 1 s b = _
    simp [two]; norm_num
  · rw [mean_rare, show mean (mk two) hit T = 1 / 5 from mean_tab T]; norm_num
  · rw [mean_rare, show mean (mk two) hit T = 1 / 5 from mean_tab T]; norm_num

example : (mk tab).Superior (3 : Fin 4) (2 : Fin 4) := by
  refine (sure_superior_iff (C := mk tab) (X := hit) (v := 100) (H := 60) (c := 12) (fun s b => ?_) (fun s b => ?_) ⟨(0 : Fin 3)⟩ (by norm_num) (by norm_num)).2
    (Eventually.of_forall fun T => ?_)
  · show tab 2 s b = _
    simp [tab]; norm_num
  · show tab 3 s b = _
    simp [tab]; norm_num
  · rw [mean_hit]; norm_num

end Numbers

end Lex.BareEqualCost

#print axioms Lex.BareEqualCost.superior_of_between
#print axioms Lex.BareEqualCost.safer_or_equal
#print axioms Lex.BareEqualCost.refund_superior
#print axioms Lex.BareEqualCost.refund_same_harm
#print axioms Lex.BareEqualCost.sure_superior_iff
#print axioms Lex.BareEqualCost.second_check_iff
