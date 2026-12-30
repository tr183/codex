import Lex.BareAnyTwo
import Lex.Subsidiarity

namespace Lex.BareChances

open Finset Contract Filter Classical

variable {W : World} {C : Contract W}

theorem expect_ite {l : C.Law} {x b : W.Being} {v w : ℝ} (h : ∀ s, C.welfare l s b = if C.bad s x then v else w)
    (φ : ℝ → ℝ) : C.expect φ l b = pBad C x * φ v + (∑ s ∈ C.states, C.prob s - pBad C x) * φ w := by
  unfold Contract.expect
  rw [← sum_ite_bad]
  exact Finset.sum_congr rfl fun s _ => by rw [h]; split_ifs <;> rfl

section Kind

variable {x y : W.Being} {lx ly : C.Law} {v w : W.Being → ℝ}

theorem kind_sub (hx : ∀ s b, C.welfare lx s b = if C.bad s x then v b else w b)
    (hy : ∀ s b, C.welfare ly s b = if C.bad s y then v b else w b) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ lx - C.value T φ ly =
      (pBad C y - pBad C x) * ∑ b ∈ W.upto T, C.chance b * (φ (w b) - φ (v b)) := by
  rw [value_eq, value_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [expect_ite (fun s => hx s b), expect_ite (fun s => hy s b)]
  ring

theorem kind_mass_pos (hvw : ∀ b, v b ≤ w b) {b₀ : W.Being} (h₀ : v b₀ < w b₀) {T : ℕ} (hT : W.gen b₀ ≤ T) :
    0 < ∑ b ∈ W.upto T, C.chance b * (id (w b) - id (v b)) :=
  Finset.sum_pos' (fun b _ => mul_nonneg (C.chance_pos b).le (sub_nonneg.2 (hvw b)))
    ⟨b₀, W.mem_upto.2 hT, mul_pos (C.chance_pos b₀) (sub_pos.2 h₀)⟩

theorem kind_prefers_iff (hx : ∀ s b, C.welfare lx s b = if C.bad s x then v b else w b)
    (hy : ∀ s b, C.welfare ly s b = if C.bad s y then v b else w b) (hvw : ∀ b, v b ≤ w b) {b₀ : W.Being}
    (h₀ : v b₀ < w b₀) : C.Prefers lx ly ↔ pBad C x ≤ pBad C y := by
  constructor
  · intro h
    obtain ⟨T, hT, hg⟩ := ((h.apply id chooser_id).and (eventually_ge_atTop (W.gen b₀))).exists
    have h1 := kind_sub hx hy T id
    have h2 := kind_mass_pos (C := C) hvw h₀ hg
    by_contra hn
    push Not at hn
    have := mul_pos (sub_pos.2 hn) h2
    nlinarith
  · intro h
    refine Prefers.of_forall fun T φ hφ => ?_
    have h1 := kind_sub hx hy T φ
    have h2 : 0 ≤ ∑ b ∈ W.upto T, C.chance b * (φ (w b) - φ (v b)) :=
      Finset.sum_nonneg fun b _ => mul_nonneg (C.chance_pos b).le (sub_nonneg.2 (hφ.1 (hvw b)))
    have := mul_nonneg (sub_nonneg.2 h) h2
    linarith

theorem kind_superior_iff (hx : ∀ s b, C.welfare lx s b = if C.bad s x then v b else w b)
    (hy : ∀ s b, C.welfare ly s b = if C.bad s y then v b else w b) (hvw : ∀ b, v b ≤ w b) {b₀ : W.Being}
    (h₀ : v b₀ < w b₀) : C.Superior lx ly ↔ pBad C x < pBad C y := by
  constructor
  · intro h
    refine lt_of_le_of_ne ((kind_prefers_iff hx hy hvw h₀).1 h.1) fun he => ?_
    obtain ⟨φ, -, hev⟩ := h.2
    obtain ⟨T, hT⟩ := hev.exists
    have := kind_sub hx hy T φ
    rw [he, sub_self, zero_mul] at this
    linarith
  · intro h
    refine ⟨(kind_prefers_iff hx hy hvw h₀).2 h.le, id, chooser_id, ?_⟩
    refine (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
    have h1 := kind_sub hx hy T id
    have := mul_pos (sub_pos.2 h) (kind_mass_pos (C := C) hvw h₀ hT)
    linarith

theorem kind_alike_iff (hx : ∀ s b, C.welfare lx s b = if C.bad s x then v b else w b)
    (hy : ∀ s b, C.welfare ly s b = if C.bad s y then v b else w b) (hvw : ∀ b, v b ≤ w b) {b₀ : W.Being}
    (h₀ : v b₀ < w b₀) : (∀ T φ, C.value T φ lx = C.value T φ ly) ↔ pBad C x = pBad C y := by
  constructor
  · intro h
    have h1 := kind_sub hx hy (W.gen b₀) id
    rw [h, sub_self] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · linarith
    · exact absurd h2 (kind_mass_pos (C := C) hvw h₀ le_rfl).ne'
  · intro h T φ
    have := kind_sub hx hy T φ
    rw [h, sub_self, zero_mul] at this
    linarith

end Kind

theorem same_stake_sub (x y : W.Being) (A B : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s x then A else B) - ∑ s ∈ C.states, C.prob s * (if C.bad s y then A else B) =
      (pBad C x - pBad C y) * (A - B) := by
  rw [sum_ite_bad, sum_ite_bad]
  ring

noncomputable def onlyBad (C : Contract W) (y x : W.Being) : ℝ :=
  ∑ s ∈ C.states, if C.bad s y ∧ ¬ C.bad s x then C.prob s else 0

section Capability

variable {x y : W.Being} {lx ly lCap lNone : C.Law} {g H c : ℝ}

theorem value_const {l : C.Law} {f : C.State → ℝ} (h : ∀ s b, C.welfare l s b = f s) (T : ℕ) :
    C.value T id l = (∑ b ∈ W.upto T, C.chance b) * ∑ s ∈ C.states, C.prob s * f s := by
  rw [value_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by simp only [Contract.expect, h, id]

theorem kind_rule_util_iff (hK : ∀ s b, C.welfare lx s b = if C.bad s x then g - H else g)
    (hCap : ∀ s b, C.welfare lCap s b = g - c)
    (hNone : ∀ s b, C.welfare lNone s b = if C.bad s x ∨ C.bad s y then g + c - H else g + c)
    (hH : 0 < H) {T : ℕ} (hT : 0 < ∑ b ∈ W.upto T, C.chance b) :
    2 * C.value T id lx ≤ C.value T id lCap + C.value T id lNone ↔ onlyBad C y x ≤ pBad C x := by
  rw [value_const hK, value_const hCap, value_const hNone]
  have e : (∑ s ∈ C.states, C.prob s * (g - c)) +
      (∑ s ∈ C.states, C.prob s * (if C.bad s x ∨ C.bad s y then g + c - H else g + c)) -
      2 * (∑ s ∈ C.states, C.prob s * (if C.bad s x then g - H else g)) =
      H * (pBad C x - onlyBad C y x) := by
    unfold onlyBad pBad
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : C.bad s x <;> by_cases h2 : C.bad s y <;> simp [h1, h2] <;> ring
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have h1 : H * (pBad C x - onlyBad C y x) < 0 := mul_neg_of_pos_of_neg hH (by linarith)
    have h2 := mul_neg_of_pos_of_neg hT (e ▸ h1)
    linarith
  · intro h
    have h1 : 0 ≤ H * (pBad C x - onlyBad C y x) := mul_nonneg hH.le (by linarith)
    have h2 := mul_nonneg hT.le (e ▸ h1)
    linarith

theorem kind_pair_le (hx : ∀ s b, C.welfare lx s b = if C.bad s x then g - H else g)
    (hy : ∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) (hCap : ∀ s b, C.welfare lCap s b = g - c)
    (hNone : ∀ s b, C.welfare lNone s b = if C.bad s x ∨ C.bad s y then g + c - H else g + c)
    (hH : 0 ≤ H) (T : ℕ) :
    C.value T id lx + C.value T id ly ≤ C.value T id lCap + C.value T id lNone := by
  rw [value_const hx, value_const hy, value_const hCap, value_const hNone, ← mul_add, ← mul_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_)
    (Finset.sum_nonneg fun b _ => (C.chance_pos b).le)
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
  by_cases h1 : C.bad s x <;> by_cases h2 : C.bad s y <;> simp [h1, h2] <;> linarith

end Capability

section Units

variable {lcen l : C.Law} {ch : W.Being} {w h : W.Being → ℝ}

theorem unit_expect (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0) (hh : ∀ b, 0 ≤ h b)
    (hin : ∀ s b, w b - h b ≤ C.welfare l s b ∧ C.welfare l s b ≤ w b)
    (hm : ∀ b, ∑ s ∈ C.states, C.prob s * (w b - C.welfare l s b) ≤ pBad C ch * h b) :
    ∀ φ, Chooser φ → ∀ b, C.expect φ lcen b ≤ C.expect φ l b := by
  intro φ hφ b
  unfold Contract.expect
  refine two_point (fun s _ => (C.prob_pos s).le) hφ (a := w b) (c := w b - h b) (by linarith [hh b]) (fun s _ => ?_)
    (fun s _ => hin s b) ?_
  · rw [hwc]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl (sub_zero _)
  · have h1 := hm b
    have h2 : ∑ s ∈ C.states, C.prob s * C.welfare lcen s b = (∑ s ∈ C.states, C.prob s) * w b - pBad C ch * h b := by
      have := sum_ite_bad (C := C) ch (h b) 0
      rw [mul_zero, add_zero] at this
      rw [← this, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [hwc]; ring
    have h3 : ∑ s ∈ C.states, C.prob s * (w b - C.welfare l s b) =
        (∑ s ∈ C.states, C.prob s) * w b - ∑ s ∈ C.states, C.prob s * C.welfare l s b := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    linarith

theorem unit_prefers (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0) (hh : ∀ b, 0 ≤ h b)
    (hin : ∀ s b, w b - h b ≤ C.welfare l s b ∧ C.welfare l s b ≤ w b)
    (hm : ∀ b, ∑ s ∈ C.states, C.prob s * (w b - C.welfare l s b) ≤ pBad C ch * h b) : C.Prefers l lcen :=
  prefers_of_expect (unit_expect hwc hh hin hm)

theorem unit_prefers_only {b₀ : W.Being} (hwc : ∀ s, C.welfare lcen s b₀ = w b₀ - if C.bad s ch then h b₀ else 0)
    (hh : 0 ≤ h b₀) (hin : ∀ s, w b₀ - h b₀ ≤ C.welfare l s b₀ ∧ C.welfare l s b₀ ≤ w b₀)
    (ho : ∀ s b, b ≠ b₀ → C.welfare l s b = C.welfare lcen s b) :
    C.Prefers l lcen ↔ ∑ s ∈ C.states, C.prob s * (w b₀ - C.welfare l s b₀) ≤ pBad C ch * h b₀ := by
  have hS : ∀ s b, b ∉ ({b₀} : Finset W.Being) → C.welfare l s b = C.welfare lcen s b :=
    fun s b hb => ho s b fun e => hb (Finset.mem_singleton.2 e)
  have hb : BareAnyTwo.Borne (C := C) (C.welfare l) (C.welfare lcen) := by
    intro s b s' b' h1 h2
    have e1 : b = b₀ := by by_contra hn; exact absurd h1 (by rw [ho s b hn]; exact lt_irrefl _)
    have e2 : b' = b₀ := by by_contra hn; exact absurd h2 (by rw [ho s' b' hn]; exact lt_irrefl _)
    subst e1; subst e2
    have hs := hwc s
    have hs' := hwc s'
    have i1 := hin s
    have i2 := hin s'
    split_ifs at hs hs' <;> constructor <;> linarith
  rw [BareAnyTwo.prefers_iff_net hS hb]
  have h2 : ∑ s ∈ C.states, C.prob s * (if C.bad s ch then h b₀ else 0) = pBad C ch * h b₀ := by
    rw [sum_ite_bad, mul_zero, add_zero]
  have h3 : BareAnyTwo.net C {b₀} (C.welfare l) (C.welfare lcen) =
      C.chance b₀ * (pBad C ch * h b₀ - ∑ s ∈ C.states, C.prob s * (w b₀ - C.welfare l s b₀)) := by
    have e : ∀ s ∈ C.states, (∑ b ∈ ({b₀} : Finset W.Being), C.prob s * C.chance b *
        (C.welfare l s b - C.welfare lcen s b)) = C.chance b₀ * (C.prob s * (if C.bad s ch then h b₀ else 0) -
          C.prob s * (w b₀ - C.welfare l s b₀)) := fun s _ => by
      rw [Finset.sum_singleton, hwc]
      ring
    unfold BareAnyTwo.net
    rw [Finset.sum_product, Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_sub_distrib, h2]
  rw [h3, mul_nonneg_iff_of_pos_left (C.chance_pos b₀), sub_nonneg]

theorem unit_superior (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0) (hh : ∀ b, 0 ≤ h b)
    (hin : ∀ s b, w b - h b ≤ C.welfare l s b ∧ C.welfare l s b ≤ w b)
    (hm : ∀ b, ∑ s ∈ C.states, C.prob s * (w b - C.welfare l s b) ≤ pBad C ch * h b)
    (hs : ∃ b, ∑ s ∈ C.states, C.prob s * (w b - C.welfare l s b) < pBad C ch * h b ∨
      ∃ s, w b - h b < C.welfare l s b ∧ C.welfare l s b < w b) : C.Superior l lcen := by
  obtain ⟨b₀, hs⟩ := hs
  have key : ∀ φ, C.expect φ lcen b₀ = pBad C ch * φ (w b₀ - h b₀) + (∑ s ∈ C.states, C.prob s - pBad C ch) * φ (w b₀) :=
    fun φ => expect_ite (fun s => by rw [hwc]; split_ifs <;> simp) φ
  have hloss : ∑ s ∈ C.states, C.prob s * (w b₀ - C.welfare l s b₀) =
      (∑ s ∈ C.states, C.prob s) * w b₀ - ∑ s ∈ C.states, C.prob s * C.welfare l s b₀ := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hall := unit_expect hwc hh hin hm
  rcases hs with hs | ⟨s₀, h1, h2⟩
  · refine superior_of_expect hall ⟨b₀, ?_⟩
    rw [key]
    simp only [Contract.expect, id]
    linarith
  · set z := C.welfare l s₀ b₀ with hz
    refine superior_of_expect' hall (φ0 := fun t => min t z) (chooser_min z) (b0 := b₀) ?_
    rw [key]
    have hd : 0 < h b₀ := by linarith

    have hchord : ∀ t, w b₀ - h b₀ ≤ t → t ≤ w b₀ →
        h b₀ * min t z ≥ h b₀ * (w b₀ - h b₀) + (z - (w b₀ - h b₀)) * (t - (w b₀ - h b₀)) := by
      intro t h3 h4
      rcases le_total t z with h5 | h5
      · rw [min_eq_left h5]; nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h2.le)]
      · rw [min_eq_right h5]; nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h4)]
    have hlt : ∑ s ∈ C.states, C.prob s * (h b₀ * (w b₀ - h b₀) + (z - (w b₀ - h b₀)) *
        (C.welfare l s b₀ - (w b₀ - h b₀))) < ∑ s ∈ C.states, C.prob s * (h b₀ * min (C.welfare l s b₀) z) := by
      refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hchord _ (hin s b₀).1 (hin s b₀).2) (C.prob_pos s).le)
        ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
      rw [← hz, min_self]
      nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]
    have e1 : ∑ s ∈ C.states, C.prob s * (h b₀ * min (C.welfare l s b₀) z) = h b₀ * C.expect (fun t => min t z) l b₀ := by
      unfold Contract.expect
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    have e2 : ∑ s ∈ C.states, C.prob s * (h b₀ * (w b₀ - h b₀) + (z - (w b₀ - h b₀)) *
        (C.welfare l s b₀ - (w b₀ - h b₀))) = (h b₀ * (w b₀ - h b₀)) * ∑ s ∈ C.states, C.prob s +
        (z - (w b₀ - h b₀)) * (∑ s ∈ C.states, C.prob s * C.welfare l s b₀ - (w b₀ - h b₀) * ∑ s ∈ C.states, C.prob s) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e1, e2] at hlt
    have hmb := hm b₀
    rw [hloss] at hmb
    rw [min_eq_left h1.le, min_eq_right h2.le]
    set P := ∑ s ∈ C.states, C.prob s
    set M := ∑ s ∈ C.states, C.prob s * C.welfare l s b₀
    set p := pBad C ch
    have h6 : (z - (w b₀ - h b₀)) * (P * w b₀ - p * h b₀) ≤ (z - (w b₀ - h b₀)) * M :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 h1.le)
    have h7 : h b₀ * (p * (w b₀ - h b₀) + (P - p) * z) < h b₀ * C.expect (fun t => min t z) l b₀ := by nlinarith
    exact lt_of_mul_lt_mul_left h7 hd.le

variable {holder : W.Being → W.Being} {x : C.State → W.Being → ℝ}

theorem own_loss (o : W.Being) (x : C.State → ℝ) (H : ℝ) (hx : ∀ s, x s ≤ H) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s o then x s else 0) ≤ pBad C o * H := by
  have := sum_ite_bad (C := C) o H 0
  rw [mul_zero, add_zero] at this
  rw [← this]
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
  split_ifs
  · exact hx s
  · exact le_rfl

theorem exit_prefers (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0)
    (hwl : ∀ s b, C.welfare l s b = w b - if C.bad s (holder b) then x s b else 0) (hx0 : ∀ s b, 0 ≤ x s b)
    (hx : ∀ s b, x s b ≤ h b) (hh : ∀ b, 0 ≤ h b) (hp : ∀ b, pBad C (holder b) ≤ pBad C ch) : C.Prefers l lcen := by
  refine unit_prefers hwc hh (fun s b => ?_) fun b => ?_
  · rw [hwl]
    split_ifs
    · constructor <;> linarith [hx0 s b, hx s b]
    · constructor <;> linarith [hh b]
  · have e : ∑ s ∈ C.states, C.prob s * (w b - C.welfare l s b) =
        ∑ s ∈ C.states, C.prob s * (if C.bad s (holder b) then x s b else 0) :=
      Finset.sum_congr rfl fun s _ => by rw [hwl]; ring
    rw [e]
    exact (own_loss (holder b) (fun s => x s b) (h b) fun s => hx s b).trans
      (mul_le_mul_of_nonneg_right (hp b) (hh b))

theorem exit_superior (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0)
    (hwl : ∀ s b, C.welfare l s b = w b - if C.bad s (holder b) then x s b else 0) (hx0 : ∀ s b, 0 ≤ x s b)
    (hx : ∀ s b, x s b ≤ h b) (hh : ∀ b, 0 ≤ h b) (hp : ∀ b, pBad C (holder b) ≤ pBad C ch)
    (hexit : ∃ s₀ b₀, C.bad s₀ (holder b₀) ∧ x s₀ b₀ < h b₀) : C.Superior l lcen := by
  obtain ⟨s₀, b₀, hbad, hlt⟩ := hexit
  have e : ∀ b, ∑ s ∈ C.states, C.prob s * (w b - C.welfare l s b) =
      ∑ s ∈ C.states, C.prob s * (if C.bad s (holder b) then x s b else 0) := fun b =>
    Finset.sum_congr rfl fun s _ => by rw [hwl]; ring
  refine unit_superior hwc hh (fun s b => ?_) (fun b => ?_) ⟨b₀, Or.inl ?_⟩
  · rw [hwl]
    split_ifs
    · constructor <;> linarith [hx0 s b, hx s b]
    · constructor <;> linarith [hh b]
  · rw [e]
    exact (own_loss (holder b) (fun s => x s b) (h b) fun s => hx s b).trans
      (mul_le_mul_of_nonneg_right (hp b) (hh b))
  · rw [e]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (hp b₀) (hh b₀))
    have := sum_ite_bad (C := C) (holder b₀) (h b₀) 0
    rw [mul_zero, add_zero] at this
    rw [← this]
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
    · split_ifs
      · exact hx s b₀
      · exact le_rfl
    · rw [ite_eq_left hbad, ite_eq_left hbad]
      exact hlt

section Pool

variable {ι : Type*} {U : Finset ι} {hu : ι → W.Being} {q : ι → ℝ}

theorem share_mem (hq : ∀ u ∈ U, 0 ≤ q u) (hq1 : ∑ u ∈ U, q u = 1) (s : C.State) :
    0 ≤ ∑ u ∈ U, q u * (if C.bad s (hu u) then 1 else 0) ∧ ∑ u ∈ U, q u * (if C.bad s (hu u) then 1 else 0) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun u h => mul_nonneg (hq u h) (by split_ifs <;> norm_num)
  · refine le_of_le_of_eq (Finset.sum_le_sum fun u h => ?_) hq1
    have := hq u h
    split_ifs <;> linarith

theorem share_mean (H : ℝ) : ∑ s ∈ C.states, C.prob s * (H * ∑ u ∈ U, q u * (if C.bad s (hu u) then 1 else 0)) =
    (∑ u ∈ U, q u * pBad C (hu u)) * H := by
  have h1 : ∀ u, pBad C (hu u) = ∑ s ∈ C.states, C.prob s * (if C.bad s (hu u) then 1 else 0) := fun u => by
    rw [sum_ite_bad, mul_one, mul_zero, add_zero]
  simp only [h1, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => by ring

theorem pool_prefers (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0) (hh : ∀ b, 0 ≤ h b)
    (hq : ∀ u ∈ U, 0 ≤ q u) (hq1 : ∑ u ∈ U, q u = 1)
    (hwp : ∀ s b, C.welfare l s b = w b - h b * ∑ u ∈ U, q u * (if C.bad s (hu u) then 1 else 0))
    (hp : ∑ u ∈ U, q u * pBad C (hu u) ≤ pBad C ch) : C.Prefers l lcen := by
  refine unit_prefers hwc hh (fun s b => ?_) fun b => ?_
  · have h1 := share_mem (C := C) (hu := hu) hq hq1 s
    rw [hwp]
    constructor <;> nlinarith [mul_nonneg (hh b) h1.1, mul_le_mul_of_nonneg_left h1.2 (hh b)]
  · have e : ∑ s ∈ C.states, C.prob s * (w b - C.welfare l s b) = (∑ u ∈ U, q u * pBad C (hu u)) * h b := by
      rw [← share_mean (C := C) (hu := hu) (h b)]
      exact Finset.sum_congr rfl fun s _ => by rw [hwp]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hp (hh b)

theorem pool_superior (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0) (hh : ∀ b, 0 ≤ h b)
    (hq : ∀ u ∈ U, 0 < q u) (hq1 : ∑ u ∈ U, q u = 1)
    (hwp : ∀ s b, C.welfare l s b = w b - h b * ∑ u ∈ U, q u * (if C.bad s (hu u) then 1 else 0))
    (hp : ∑ u ∈ U, q u * pBad C (hu u) ≤ pBad C ch) {b₀ : W.Being} (h₀ : 0 < h b₀)
    (hmix : ∃ s, ∃ u ∈ U, ∃ u' ∈ U, C.bad s (hu u) ∧ ¬ C.bad s (hu u')) : C.Superior l lcen := by
  have hq0 : ∀ u ∈ U, 0 ≤ q u := fun u h => (hq u h).le
  refine unit_superior hwc hh (fun s b => ?_) (fun b => ?_) ⟨b₀, Or.inr ?_⟩
  · have h1 := share_mem (C := C) (hu := hu) hq0 hq1 s
    rw [hwp]
    constructor <;> nlinarith [mul_nonneg (hh b) h1.1, mul_le_mul_of_nonneg_left h1.2 (hh b)]
  · have e : ∑ s ∈ C.states, C.prob s * (w b - C.welfare l s b) = (∑ u ∈ U, q u * pBad C (hu u)) * h b := by
      rw [← share_mean (C := C) (hu := hu) (h b)]
      exact Finset.sum_congr rfl fun s _ => by rw [hwp]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hp (hh b)
  · obtain ⟨s, u, hu1, u', hu2, hb, hnb⟩ := hmix
    refine ⟨s, ?_⟩
    have l0 : 0 < ∑ u ∈ U, q u * (if C.bad s (hu u) then (1 : ℝ) else 0) :=
      Finset.sum_pos' (fun v hv => mul_nonneg (hq0 v hv) (by split_ifs <;> norm_num))
        ⟨u, hu1, by rw [ite_eq_left hb, mul_one]; exact hq u hu1⟩
    have l1 : ∑ u ∈ U, q u * (if C.bad s (hu u) then (1 : ℝ) else 0) < 1 := by
      refine lt_of_lt_of_eq (Finset.sum_lt_sum (fun v hv => ?_) ⟨u', hu2, ?_⟩) hq1
      · have := hq0 v hv
        split_ifs <;> linarith
      · rw [ite_eq_right hnb, mul_zero]
        exact hq u' hu2
    rw [hwp]
    constructor <;> nlinarith [mul_pos h₀ l0, mul_lt_mul_of_pos_left l1 h₀]

theorem split_mean_le_iff {K : ℝ} (hK : 0 < K) :
    ∑ s ∈ C.states, C.prob s * (K * ∑ u ∈ U, q u * (if C.bad s (hu u) then 1 else 0)) ≤
      ∑ s ∈ C.states, C.prob s * (if C.bad s ch then K else 0) ↔ ∑ u ∈ U, q u * pBad C (hu u) ≤ pBad C ch := by
  rw [share_mean, sum_ite_bad, mul_zero, add_zero]
  exact mul_le_mul_iff_left₀ hK

theorem all_bad_le {u₀ : ι} (hu₀ : u₀ ∈ U) (hp : pBad C (hu u₀) ≤ pBad C ch) :
    ∑ s ∈ C.states with ∀ u ∈ U, C.bad s (hu u), C.prob s ≤ pBad C ch :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _ fun _ _ hs => hs u₀ hu₀)
    fun s _ _ => (C.prob_pos s).le).trans hp

end Pool

theorem containment_prefers {ι : Type*} {U : Finset ι} {hu : ι → W.Being} {unit : W.Being → ι} {q : ι → ℝ} {K : ℝ}
    {D : ℝ → ℝ} {hc hl : W.Being → ℝ}
    (hS : Subsidiarity.ContainmentSetting C lcen l U hu unit q ch K D w hc hl)
    (hp : ∀ u ∈ U, pBad C (hu u) ≤ pBad C ch) : C.Prefers l lcen := by
  have hD0K : D 0 ≤ D K := hS.D_mono ⟨le_rfl, hS.K_nonneg⟩ ⟨hS.K_nonneg, le_rfl⟩ hS.K_nonneg
  have hch : ∀ s b, C.welfare lcen s b = (w b - D 0) - if C.bad s ch then hc b + (D K - D 0) else 0 := fun s b => by
    rw [hS.welfare_cen]; split_ifs <;> ring
  have hDs : ∀ s, D (∑ u ∈ U, q u * if C.bad s (hu u) then K else 0) ≤
      D 0 + (D K - D 0) * ∑ u ∈ U, q u * (if C.bad s (hu u) then 1 else 0) := fun s => by
    have h1 := hS.D_convex.map_sum_le (t := U) (w := q) (p := fun u => if C.bad s (hu u) then K else 0) hS.q_nonneg
      hS.q_sum fun _ _ => Set.mem_univ _
    simp only [smul_eq_mul] at h1
    refine h1.trans (le_of_eq ?_)
    calc ∑ u ∈ U, q u * D (if C.bad s (hu u) then K else 0)
        = ∑ u ∈ U, (q u * D 0 + (D K - D 0) * (q u * (if C.bad s (hu u) then 1 else 0))) :=
          Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hS.q_sum, one_mul, Finset.mul_sum]
  refine unit_prefers hch (fun b => by linarith [hS.hl_nonneg b, hS.hl_le b]) (fun s b => ?_) fun b => ?_
  · have hm := hS.harm_mem s
    have h1 := hS.D_mono ⟨le_rfl, hS.K_nonneg⟩ hm hm.1
    have h2 := hS.D_mono hm ⟨hS.K_nonneg, le_rfl⟩ hm.2
    rw [hS.welfare_loc]
    split_ifs <;> constructor <;> linarith [hS.hl_nonneg b, hS.hl_le b]
  · have hq : ∑ u ∈ U, q u * pBad C (hu u) ≤ pBad C ch := by
      calc _ ≤ ∑ u ∈ U, q u * pBad C ch :=
            Finset.sum_le_sum fun u h => mul_le_mul_of_nonneg_left (hp u h) (hS.q_nonneg u h)
        _ = _ := by rw [← Finset.sum_mul, hS.q_sum, one_mul]
    have h1 := own_loss (C := C) (hu (unit b)) (fun _ => hl b) (hc b) fun _ => hS.hl_le b
    have h2 := (mul_le_mul_of_nonneg_right (hp _ (hS.unit_mem b)) ((hS.hl_nonneg b).trans (hS.hl_le b)))
    have h3 := mul_le_mul_of_nonneg_right hq (sub_nonneg.2 hD0K)
    rw [← share_mean (C := C) (hu := hu) (D K - D 0)] at h3
    calc ∑ s ∈ C.states, C.prob s * (w b - D 0 - C.welfare l s b)
        ≤ ∑ s ∈ C.states, (C.prob s * (if C.bad s (hu (unit b)) then hl b else 0) +
          C.prob s * ((D K - D 0) * ∑ u ∈ U, q u * (if C.bad s (hu u) then 1 else 0))) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
          rw [hS.welfare_loc]
          linarith [hDs s]
      _ ≤ pBad C ch * (hc b + (D K - D 0)) := by
          rw [Finset.sum_add_distrib]
          linarith

end Units

theorem ec_iff_no_trait : C.EqualBadChance ↔ ∀ (T : Set W.Being) (b b' : W.Being), W.actor b → W.actor b' → b ∈ T →
    b' ∉ T → pBad C b = pBad C b' := by
  constructor
  · intro hE T b b' hb hb' _ _
    exact hE b b' hb hb'
  · intro h b b' hb hb'
    by_cases e : b' = b
    · rw [e]
    · exact h {b} b b' hb hb' rfl e

theorem trait_mean (T : ℕ) (π : W.Being → Prop) :
    ∑ s ∈ C.states, ∑ b ∈ W.upto T, (if C.bad s b ∧ π b then C.prob s * C.chance b else 0) =
      ∑ b ∈ W.upto T with π b, C.chance b * pBad C b := by
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold pBad
  by_cases h : π b
  · rw [ite_eq_left h, Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by by_cases h1 : C.bad s b <;> simp [h, h1, mul_comm]
  · simp [h]

namespace Models

open SmallTable
open Checks.TwoOffices (world)

noncomputable def tab (l : Bool) (s : Fin 3) (_ : Fin 5) : ℝ :=
  if l then (if s = 0 then 5 else 2) else (if s = 0 then 2 else 5)

theorem bad0 (s : Fin 3) : GroupLift.Example.badE s 0 ↔ s = 0 := by fin_cases s <;> decide

theorem bad1 (s : Fin 3) : GroupLift.Example.badE s 1 ↔ s ≠ 0 := by fin_cases s <;> decide

theorem ite0 (s : Fin 3) [Decidable ((mk tab).bad s (0 : Fin 5))] (A B : ℝ) :
    (if (mk tab).bad s (0 : Fin 5) then A else B) = if s = 0 then A else B := by
  by_cases h : s = 0
  · rw [ite_eq_left (show (mk tab).bad s (0 : Fin 5) from (bad0 s).2 h), ite_eq_left h]
  · rw [ite_eq_right (show ¬ (mk tab).bad s (0 : Fin 5) from fun e => h ((bad0 s).1 e)), ite_eq_right h]

theorem ite1 (s : Fin 3) [Decidable ((mk tab).bad s (1 : Fin 5))] (A B : ℝ) :
    (if (mk tab).bad s (1 : Fin 5) then A else B) = if s = 0 then B else A := by
  by_cases h : s = 0
  · rw [ite_eq_right (show ¬ (mk tab).bad s (1 : Fin 5) from fun e => (bad1 s).1 e h), ite_eq_left h]
  · rw [ite_eq_left (show (mk tab).bad s (1 : Fin 5) from (bad1 s).2 h), ite_eq_right h]

theorem pBad0 : pBad (mk tab) (0 : Fin 5) = 1 := by
  have := sum_ite_bad (C := mk tab) (0 : Fin 5) 1 0
  rw [mul_one, mul_zero, add_zero] at this
  refine this.symm.trans ((Finset.sum_congr rfl fun s _ => congrArg ((mk tab).prob s * ·) (@ite0 s (propDecidable _) 1 0)).trans ?_)
  show ∑ s : Fin 3, (1 : ℝ) * (if s = 0 then 1 else 0) = 1
  rw [Fin.sum_univ_three]
  norm_num [Fin.ext_iff]

theorem pBad1 : pBad (mk tab) (1 : Fin 5) = 2 := by
  have := sum_ite_bad (C := mk tab) (1 : Fin 5) 1 0
  rw [mul_one, mul_zero, add_zero] at this
  refine this.symm.trans ((Finset.sum_congr rfl fun s _ => congrArg ((mk tab).prob s * ·) (@ite1 s (propDecidable _) 1 0)).trans ?_)
  show ∑ s : Fin 3, (1 : ℝ) * (if s = 0 then 0 else 1) = 2
  rw [Fin.sum_univ_three]
  norm_num [Fin.ext_iff]

theorem not_ec : ¬ (mk tab).EqualBadChance := fun h => by
  have : pBad (mk tab) (0 : Fin 5) = pBad (mk tab) (1 : Fin 5) := h _ _ trivial trivial
  rw [pBad0, pBad1] at this
  norm_num at this

theorem kind_superior : (mk tab).Superior false true := by
  refine (kind_superior_iff (C := mk tab) (x := (0 : Fin 5)) (y := (1 : Fin 5)) (v := fun _ => 2) (w := fun _ => 5)
    (fun s b => ?_) (fun s b => ?_) (fun _ => by norm_num) (b₀ := (0 : Fin 5)) (by norm_num)).2 ?_
  · rw [ite0]
    rfl
  · rw [ite1]
    rfl
  · rw [pBad0, pBad1]
    norm_num

end Models

end Lex.BareChances
