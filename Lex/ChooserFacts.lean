import Lex.Basic

open Finset

namespace Lex.Chooser

section One

variable {φ : ℝ → ℝ}

theorem secant_le_of_concave (hφ : ConcaveOn ℝ Set.univ φ) {x₁ y₁ x₂ y₂ : ℝ} (h1 : x₁ < y₁) (h2 : x₂ < y₂)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : (φ y₂ - φ x₂) * (y₁ - x₁) ≤ (φ y₁ - φ x₁) * (y₂ - x₂) := by
  have hg : ConvexOn ℝ Set.univ (fun x => -φ x) := hφ.neg
  have e1 := hg.secant_mono (a := x₁) (x := y₁) (y := y₂) trivial trivial trivial h1.ne' (by linarith) hy
  have e2 := hg.secant_mono (a := y₂) (x := x₁) (y := x₂) trivial trivial trivial (by linarith) h2.ne hx
  have hL : 0 < y₂ - x₁ := by linarith
  rw [div_le_div_iff₀ (by linarith) hL] at e1
  rw [show x₁ - y₂ = -(y₂ - x₁) by ring, show x₂ - y₂ = -(y₂ - x₂) by ring, div_neg, div_neg, neg_le_neg_iff,
    div_le_div_iff₀ (by linarith) hL] at e2
  have k1 := mul_le_mul_of_nonneg_right e1 (by linarith : (0 : ℝ) ≤ y₂ - x₂)
  have k2 := mul_le_mul_of_nonneg_right e2 (by linarith : (0 : ℝ) ≤ y₁ - x₁)
  have key : (φ y₂ - φ x₂) * (y₁ - x₁) * (y₂ - x₁) ≤ (φ y₁ - φ x₁) * (y₂ - x₂) * (y₂ - x₁) := by nlinarith
  exact le_of_mul_le_mul_right key hL

theorem secant_le'_of_concave (hφ : ConcaveOn ℝ Set.univ φ) {x₁ y₁ x₂ y₂ : ℝ} (h1 : x₁ ≤ y₁) (h2 : x₂ ≤ y₂)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : (φ y₂ - φ x₂) * (y₁ - x₁) ≤ (φ y₁ - φ x₁) * (y₂ - x₂) := by
  rcases h1.eq_or_lt with e1 | h1
  · subst e1; simp
  rcases h2.eq_or_lt with e2 | h2
  · subst e2; simp
  exact secant_le_of_concave hφ h1 h2 hx hy

theorem secant_le (hφ : Chooser φ) {x₁ y₁ x₂ y₂ : ℝ} (h1 : x₁ < y₁) (h2 : x₂ < y₂) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    (φ y₂ - φ x₂) * (y₁ - x₁) ≤ (φ y₁ - φ x₁) * (y₂ - x₂) :=
  secant_le_of_concave hφ.2 h1 h2 hx hy

theorem secant_le' (hφ : Chooser φ) {x₁ y₁ x₂ y₂ : ℝ} (h1 : x₁ ≤ y₁) (h2 : x₂ ≤ y₂) (hx : x₁ ≤ x₂)
    (hy : y₁ ≤ y₂) : (φ y₂ - φ x₂) * (y₁ - x₁) ≤ (φ y₁ - φ x₁) * (y₂ - x₂) :=
  secant_le'_of_concave hφ.2 h1 h2 hx hy

theorem gain_loss_weighted (hφ : Chooser φ) {α β x₁ y₁ x₂ y₂ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hg : x₁ ≤ y₁)
    (hl : y₂ ≤ x₂) (hsep : x₂ ≤ x₁) (hsum : α * (y₁ - x₁) ≤ β * (x₂ - y₂)) :
    α * (φ y₁ - φ x₁) ≤ β * (φ x₂ - φ y₂) := by
  have hs := secant_le' hφ hl hg (hl.trans hsep) (hsep.trans hg)
  have hΔl : 0 ≤ φ x₂ - φ y₂ := sub_nonneg.2 (hφ.1 hl)
  rcases hl.eq_or_lt with he | hlt
  · subst he
    simp only [sub_self, mul_zero] at hsum ⊢
    have h0 : α * (y₁ - x₁) = 0 := le_antisymm hsum (mul_nonneg hα (by linarith))
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rw [h0, zero_mul]
    · have : y₁ = x₁ := by linarith
      rw [this, sub_self, mul_zero]
  · have hpos : 0 < x₂ - y₂ := by linarith
    have k : (x₂ - y₂) * (α * (φ y₁ - φ x₁)) ≤ (x₂ - y₂) * (β * (φ x₂ - φ y₂)) := by
      nlinarith [mul_le_mul_of_nonneg_left hs hα, mul_le_mul_of_nonneg_right hsum hΔl]
    exact le_of_mul_le_mul_left k hpos

theorem two_point_spread (hφ : Chooser φ) {a b c d : ℝ} (hab : a ≤ b) (hac : a ≤ c) (hs : a + d ≤ b + c) :
    φ a + φ d ≤ φ b + φ c := by
  have hd : φ d ≤ φ (b + c - a) := hφ.1 (by linarith)
  suffices φ a + φ (b + c - a) ≤ φ b + φ c by linarith
  have h := secant_le' hφ hab (by linarith : c ≤ b + c - a) hac (by linarith : b ≤ b + c - a)
  rcases hab.eq_or_lt with h0 | hlt
  · rw [← h0, add_sub_cancel_left]
  · have e : b + c - a - c = b - a := by ring
    rw [e] at h
    have := le_of_mul_le_mul_right h (by linarith : 0 < b - a)
    linarith

theorem drop_ratio (hφ : Chooser φ) (w : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b * (φ w - φ (w - a)) ≤ a * (φ w - φ (w - b)) := by
  rcases ha.eq_or_lt with h0 | hpos
  · subst h0; simp
  have := secant_le hφ (x₁ := w - b) (y₁ := w) (x₂ := w - a) (y₂ := w) (by linarith) (by linarith) (by linarith)
    le_rfl
  have e1 : w - (w - b) = b := by ring
  have e2 : w - (w - a) = a := by ring
  rw [e1, e2] at this
  linarith

theorem concave_three_of_concave (hφ : ConcaveOn ℝ Set.univ φ) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (c - b) * φ a + (b - a) * φ c ≤ (c - a) * φ b := by
  have hca : 0 < c - a := by linarith
  set θ := (c - b) / (c - a) with hθ
  have hθc : θ * (c - a) = c - b := div_mul_cancel₀ _ hca.ne'
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hca.le
  have hθ1 : θ ≤ 1 := (div_le_one hca).2 (by linarith)
  have h := hφ.2 (Set.mem_univ a) (Set.mem_univ c) hθ0 (by linarith : 0 ≤ 1 - θ) (by ring)
  have hb : θ • a + (1 - θ) • c = b := by
    simp only [smul_eq_mul]; linarith
  rw [hb] at h
  simp only [smul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left h hca.le
  have e1 : (c - a) * (θ * φ a) = (c - b) * φ a := by rw [← hθc]; ring
  have e2 : (c - a) * ((1 - θ) * φ c) = (b - a) * φ c := by
    have : (c - a) * (1 - θ) = b - a := by linarith
    rw [← this]; ring
  rw [mul_add, e1, e2] at h'
  exact h'

theorem concave_three (hφ : Chooser φ) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (c - b) * φ a + (b - a) * φ c ≤ (c - a) * φ b :=
  concave_three_of_concave hφ.2 hab hbc

theorem chord_of_concave (hφ : ConcaveOn ℝ Set.univ φ) {u t v : ℝ} (h1 : u ≤ t) (h2 : t ≤ v) :
    (v - t) * φ u + (t - u) * φ v ≤ (v - u) * φ t := by
  rcases h1.eq_or_lt with e | h1
  · subst e; apply le_of_eq; ring
  rcases h2.eq_or_lt with e | h2
  · subst e; apply le_of_eq; ring
  exact concave_three_of_concave hφ h1 h2

theorem chord (hφ : Chooser φ) {u t v : ℝ} (h1 : u ≤ t) (h2 : t ≤ v) :
    (v - t) * φ u + (t - u) * φ v ≤ (v - u) * φ t :=
  chord_of_concave hφ.2 h1 h2

theorem jensen2 (hφ : Chooser φ) {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * φ a + (1 - p) * φ b ≤ φ (p * a + (1 - p) * b) := by
  have := hφ.2.2 (Set.mem_univ a) (Set.mem_univ b) hp0 (by linarith : 0 ≤ 1 - p) (by ring)
  simpa only [smul_eq_mul] using this

theorem comp_affine (hφ : Chooser φ) {a : ℝ} (ha : 0 ≤ a) (c : ℝ) : Chooser fun y => φ (a * y + c) := by
  refine ⟨fun x y h => hφ.1 (by nlinarith), convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have := hφ.2.2 (Set.mem_univ (a * x + c)) (Set.mem_univ (a * y + c)) hs ht hst
  simp only [smul_eq_mul] at this ⊢
  refine this.trans (le_of_eq (congrArg φ ?_))
  linear_combination c * hst

theorem comp_shift (hφ : Chooser φ) (c : ℝ) : Chooser fun y => φ (y + c) := by
  simpa only [one_mul] using comp_affine hφ zero_le_one c

theorem comp (hφ : Chooser φ) {k : ℝ → ℝ} (hk : Chooser k) : Chooser (φ ∘ k) := by
  refine ⟨hφ.1.comp hk.1, convex_univ, ?_⟩
  intro x _ y _ s t hs ht hst
  have h1 := hk.2.2 (Set.mem_univ x) (Set.mem_univ y) hs ht hst
  have h2 := hφ.2.2 (Set.mem_univ (k x)) (Set.mem_univ (k y)) hs ht hst
  simp only [smul_eq_mul, Function.comp] at h1 h2 ⊢
  exact h2.trans (hφ.1 h1)

end One

section Lotteries

noncomputable def lossLot (φ : ℝ → ℝ) (w q H : ℝ) : ℝ := q * φ (w - H) + (1 - q) * φ w

theorem lossLot_le_self {φ : ℝ → ℝ} (hφ : Chooser φ) {w q H : ℝ} (hq : 0 ≤ q) (hH : 0 ≤ H) :
    lossLot φ w q H ≤ φ w := by
  have h1 := hφ.1 (show w - H ≤ w by linarith)
  unfold lossLot
  nlinarith

theorem drops_iff {w a b c H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hH : 0 ≤ H) :
    (∀ φ, Chooser φ → a * (φ w - φ (w - c)) ≤ b * (φ w - φ (w - H))) ↔
      a = 0 ∨ c = 0 ∨ (c ≤ H ∧ a * c ≤ b * H) := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨ha0, hc0, hor⟩ := hn
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    by_cases hle : c ≤ H
    · have := h id chooser_id
      simp only [id] at this
      have := hor hle
      nlinarith
    · push Not at hle
      have := h _ (chooser_min (w - H))
      simp only [min_self, min_eq_right (by linarith : w - H ≤ w),
        min_eq_left (by linarith : w - c ≤ w - H)] at this
      nlinarith
  · rintro (h0 | h0 | ⟨hle, hexp⟩) φ hφ
    · have := hφ.1 (by linarith : w - H ≤ w)
      rw [h0, zero_mul]; nlinarith
    · rw [h0, sub_zero, sub_self, mul_zero]
      have := hφ.1 (by linarith : w - H ≤ w)
      nlinarith
    · have hDH : 0 ≤ φ w - φ (w - H) := sub_nonneg.2 (hφ.1 (by linarith))
      rcases hc.eq_or_lt with h0 | hcpos
      · rw [← h0, sub_zero, sub_self, mul_zero]; nlinarith
      have hHpos : 0 < H := lt_of_lt_of_le hcpos hle
      have hr := drop_ratio hφ w hc hle
      have k : H * (a * (φ w - φ (w - c))) ≤ H * (b * (φ w - φ (w - H))) := by
        nlinarith [mul_le_mul_of_nonneg_left hr ha, mul_le_mul_of_nonneg_right hexp hDH]
      exact le_of_mul_le_mul_left k hHpos

theorem two_lotteries_iff {w q₁ q₂ H₁ H₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₁' : q₁ ≤ 1) (hq₂ : 0 ≤ q₂) (hq₂' : q₂ ≤ 1)
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) :
    (∀ φ, Chooser φ → lossLot φ w q₂ H₂ ≤ lossLot φ w q₁ H₁) ↔
      (q₁ = 0 ∨ H₁ = 0) ∨ (H₁ ≤ H₂ ∧ q₁ * H₁ ≤ q₂ * H₂) := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨⟨hq0, hH0⟩, hor⟩ := hn
    have hq : 0 < q₁ := lt_of_le_of_ne hq₁ (Ne.symm hq0)
    have hH : 0 < H₁ := lt_of_le_of_ne hH₁ (Ne.symm hH0)
    by_cases hle : H₁ ≤ H₂
    · have := h id chooser_id
      simp only [lossLot, id] at this
      have := hor hle
      nlinarith
    · push Not at hle
      have := h _ (chooser_min (w - H₂))
      simp only [lossLot, min_self, min_eq_right (by linarith : w - H₂ ≤ w),
        min_eq_left (by linarith : w - H₁ ≤ w - H₂)] at this
      nlinarith
  · rintro ((h0 | h0) | ⟨hle, hexp⟩) φ hφ
    · simp only [lossLot, h0, zero_mul, sub_zero, one_mul, zero_add]
      have := hφ.1 (by linarith : w - H₂ ≤ w)
      nlinarith
    · simp only [lossLot, h0, sub_zero]
      have := hφ.1 (by linarith : w - H₂ ≤ w)
      nlinarith
    · have hD2 : 0 ≤ φ w - φ (w - H₂) := by linarith [hφ.1 (by linarith : w - H₂ ≤ w)]
      rcases eq_or_lt_of_le hH₁ with hH0 | hH
      · simp only [lossLot, ← hH0, sub_zero]; nlinarith
      rcases eq_or_lt_of_le hle with heq | hlt
      · subst heq
        have : q₁ ≤ q₂ := le_of_mul_le_mul_right hexp hH
        simp only [lossLot]; nlinarith
      · have h3 := concave_three hφ (by linarith : w - H₂ < w - H₁) (by linarith : w - H₁ < w)
        have key : H₂ * (φ w - φ (w - H₁)) ≤ H₁ * (φ w - φ (w - H₂)) := by nlinarith
        have hH2 : 0 < H₂ := by linarith
        have : H₂ * (q₁ * (φ w - φ (w - H₁))) ≤ H₂ * (q₂ * (φ w - φ (w - H₂))) := by nlinarith
        have := le_of_mul_le_mul_left this hH2
        simp only [lossLot]; nlinarith

theorem sure_cost_iff {w c q q' H : ℝ} (hc : 0 ≤ c) (hcH : c ≤ H) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hq' : 0 ≤ q') (hq'1 : q' ≤ 1) :
    (∀ φ, Chooser φ → lossLot φ (w - c) q' H ≤ lossLot φ w q H) ↔ q * (H - c) ≤ q' * H := by
  constructor
  · intro h
    have := h _ (chooser_min (w - c))
    simp only [lossLot, min_self, min_eq_left (by linarith : w - c - H ≤ w - c),
      min_eq_left (by linarith : w - H ≤ w - c), min_eq_right (by linarith : w - c ≤ w)] at this
    nlinarith
  · intro hcond φ hφ
    have hBE := hφ.1 (by linarith : w - H ≤ w)
    have hDE := hφ.1 (by linarith : w - c ≤ w)
    have hBD := hφ.1 (by linarith : w - H ≤ w - c)
    have hAB := hφ.1 (by linarith : w - c - H ≤ w - H)
    rcases eq_or_lt_of_le hc with hc0 | hc0
    · subst hc0
      have hqq : q * H ≤ q' * H := by linarith
      simp only [lossLot, sub_zero]
      rcases eq_or_lt_of_le (show (0:ℝ) ≤ H by linarith) with hH | hH
      · subst hH; simp only [sub_zero]; nlinarith
      · have : q ≤ q' := le_of_mul_le_mul_right hqq hH
        nlinarith
    rcases eq_or_lt_of_le hcH with hcH' | hcH'
    · subst hcH'
      have hAD := hφ.1 (by linarith : w - c - c ≤ w - c)
      simp only [lossLot]
      nlinarith
    · have h3 := concave_three hφ (by linarith : w - c - H < w - H) (by linarith : w - H < w - c)
      have e1 : (w - c - (w - H)) = H - c := by ring
      have e2 : (w - H - (w - c - H)) = c := by ring
      have e3 : (w - c - (w - c - H)) = H := by ring
      rw [e1, e2, e3] at h3
      have hHc : 0 < H - c := by linarith
      simp only [lossLot]
      set A := φ (w - c - H)
      set B := φ (w - H)
      set D := φ (w - c)
      set E := φ w
      have goal : (H - c) * (q' * A + (1 - q') * D) ≤ (H - c) * (q * B + (1 - q) * E) := by
        by_cases hμ : q' * H ≤ H - c
        · nlinarith [mul_le_mul_of_nonneg_left h3 hq', mul_nonneg (sub_nonneg.2 hcond) (sub_nonneg.2 hBE),
            mul_nonneg (sub_nonneg.2 hμ) (sub_nonneg.2 hDE)]
        · push Not at hμ
          nlinarith [mul_le_mul_of_nonneg_left h3 hq', mul_nonneg (le_of_lt (sub_pos.2 hμ)) (sub_nonneg.2 hBD),
            mul_nonneg hq (sub_nonneg.2 hBE), mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 hBE)]
      exact le_of_mul_le_mul_left goal hHc

theorem sure_cost_of_ge {w c q q' H : ℝ} (hH : 0 ≤ H) (hcH : H ≤ c) (hq1 : q ≤ 1) (hq : 0 ≤ q)
    (hq' : 0 ≤ q') (hq'1 : q' ≤ 1) {φ : ℝ → ℝ} (hφ : Chooser φ) : lossLot φ (w - c) q' H ≤ lossLot φ w q H := by
  have h1 := hφ.1 (by linarith : w - c - H ≤ w - H)
  have h2 := hφ.1 (by linarith : w - c ≤ w - H)
  have h3 := hφ.1 (by linarith : w - H ≤ w)
  simp only [lossLot]
  nlinarith

theorem sure_cost_unanimous_iff {w c q q' H : ℝ} (hc : 0 < c) (hH : 0 < H) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hq' : 0 ≤ q') (hq'1 : q' ≤ 1) :
    (∀ φ, Chooser φ → lossLot φ w q H ≤ lossLot φ (w - c) q' H) ↔ q' = 0 ∧ c ≤ q * H := by
  constructor
  · intro h
    have hq'0 : q' = 0 := by
      set m := min (w - H) (w - c)
      have hm1 : m ≤ w - H := min_le_left _ _
      have hm2 : m ≤ w - c := min_le_right _ _
      have hm3 : w - c - H < m := lt_min (by linarith) (by linarith)
      have := h _ (chooser_min m)
      simp only [lossLot, min_eq_right hm1, min_eq_right (hm1.trans (by linarith : w - H ≤ w)),
        min_eq_left hm3.le, min_eq_right hm2] at this
      by_contra hne
      have hpos : 0 < q' := lt_of_le_of_ne hq' (Ne.symm hne)
      nlinarith
    refine ⟨hq'0, ?_⟩
    have := h id chooser_id
    simp only [lossLot, id, hq'0] at this
    nlinarith
  · rintro ⟨rfl, hcq⟩ φ hφ
    have hc' := hφ.2.2 (Set.mem_univ (w - H)) (Set.mem_univ w) hq (by linarith : 0 ≤ 1 - q) (by ring)
    simp only [smul_eq_mul] at hc'
    have e : q * (w - H) + (1 - q) * w = w - q * H := by ring
    rw [e] at hc'
    have hm : φ (w - q * H) ≤ φ (w - c) := hφ.1 (by linarith)
    simp only [lossLot]
    linarith

theorem util_sure_cost_iff {w c q q' H : ℝ} : lossLot id w q H ≤ lossLot id (w - c) q' H ↔ c ≤ (q - q') * H := by
  simp only [lossLot, id]
  constructor <;> intro h <;> nlinarith

theorem cautious_sure_cost {w c q q' H : ℝ} (hc : 0 < c) (hH : 0 ≤ H) (hq' : 0 < q') (hq'1 : q' ≤ 1) (hq1 : q ≤ 1)
    (hq : 0 ≤ q) :
    lossLot (fun x => min x (w - H)) (w - c) q' H < lossLot (fun x => min x (w - H)) w q H := by
  simp only [lossLot, min_self, min_eq_right (by linarith : w - H ≤ w)]
  rcases le_total c H with hcH | hcH
  · rw [min_eq_left (by linarith : w - c - H ≤ w - H), min_eq_right (by linarith : w - H ≤ w - c)]
    nlinarith
  · rw [min_eq_left (by linarith : w - c - H ≤ w - H), min_eq_left (by linarith : w - c ≤ w - H)]
    nlinarith

theorem popLot_eq {n P H : ℝ} (hn : 0 < n) (w : ℝ) (φ : ℝ → ℝ) :
    P * φ (w - H) + (n - P) * φ w = n * lossLot φ w (P / n) H := by
  unfold lossLot
  field_simp

end Lotteries

section NoCross

variable {ι : Type*}

theorem sum_chooser_le_of_noCross {S : Finset ι} {w x y : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, x i < y i → y j < x j → x j ≤ x i)
    (hsum : ∑ i ∈ S, w i * y i ≤ ∑ i ∈ S, w i * x i) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ i ∈ S, w i * φ (y i) ≤ ∑ i ∈ S, w i * φ (x i) := by
  classical
  set G := S.filter fun i => x i < y i with hG
  by_cases hne : G.Nonempty
  · set f : ι → ℝ := fun i => (φ (y i) - φ (x i)) / (y i - x i) with hf
    obtain ⟨i0, hi0G, hs⟩ := Finset.exists_mem_eq_sup' hne f
    have hi0 : i0 ∈ S ∧ x i0 < y i0 := by simpa [hG] using hi0G
    set s := G.sup' hne f with hsdef
    have hd0 : 0 < y i0 - x i0 := by linarith [hi0.2]
    have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (sub_nonneg.2 (hφ.1 hi0.2.le)) hd0.le
    have e0 : φ (y i0) - φ (x i0) = s * (y i0 - x i0) := by rw [hs]; exact (div_mul_cancel₀ _ hd0.ne').symm
    have key : ∀ i ∈ S, φ (y i) - φ (x i) ≤ s * (y i - x i) := by
      intro i hi
      rcases lt_trichotomy (y i) (x i) with hlt | heq | hgt
      ·
        have hsl := secant_le hφ (x₁ := y i) (y₁ := x i) (x₂ := x i0) (y₂ := y i0) hlt hi0.2
          ((hlt.le).trans (hsep i0 hi0.1 i hi hi0.2 hlt)) ((hsep i0 hi0.1 i hi hi0.2 hlt).trans hi0.2.le)
        rw [e0] at hsl
        have h1 : (y i0 - x i0) * (s * (x i - y i)) ≤ (y i0 - x i0) * (φ (x i) - φ (y i)) := by nlinarith [hsl]
        have := le_of_mul_le_mul_left h1 hd0
        linarith
      · rw [heq]; simp
      · have hiG : i ∈ G := by simp [hG, hi, hgt]
        have hle : f i ≤ s := Finset.le_sup' f hiG
        have hpos : 0 < y i - x i := by linarith
        calc φ (y i) - φ (x i) = f i * (y i - x i) := (div_mul_cancel₀ _ hpos.ne').symm
          _ ≤ s * (y i - x i) := mul_le_mul_of_nonneg_right hle hpos.le
    have h1 : ∑ i ∈ S, w i * (φ (y i) - φ (x i)) ≤ ∑ i ∈ S, w i * (s * (y i - x i)) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (key i hi) (hw i hi)
    have e1 : ∑ i ∈ S, w i * (φ (y i) - φ (x i)) = ∑ i ∈ S, w i * φ (y i) - ∑ i ∈ S, w i * φ (x i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i ∈ S, w i * (s * (y i - x i)) = s * (∑ i ∈ S, w i * y i - ∑ i ∈ S, w i * x i) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : s * (∑ i ∈ S, w i * y i - ∑ i ∈ S, w i * x i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)
    linarith
  · have hno : ∀ i ∈ S, y i ≤ x i := by
      intro i hi
      by_contra h
      exact hne ⟨i, by simp [hG, hi, not_le.1 h]⟩
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (hno i hi)) (hw i hi)

theorem sum_cautious_lt_of_noCross {S : Finset ι} {w x y : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, x i < y i → y j < x j → x j ≤ x i) {j₀ : ι} (hj₀ : j₀ ∈ S) (hw₀ : 0 < w j₀)
    (hloss : y j₀ < x j₀) :
    ∑ i ∈ S, w i * min (y i) (x j₀) < ∑ i ∈ S, w i * min (x i) (x j₀) := by
  apply Finset.sum_lt_sum
  · intro i hi
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    rcases lt_or_ge (x i) (y i) with hg | hng
    · have := hsep i hi j₀ hj₀ hg hloss
      rw [min_eq_right this, min_eq_right (this.trans hg.le)]
    · exact min_le_min_right _ hng
  · refine ⟨j₀, hj₀, ?_⟩
    rw [min_eq_left hloss.le, min_self]
    exact mul_lt_mul_of_pos_left hloss hw₀

end NoCross

section Threshold

theorem two_error_lt_iff {A B q : ℝ} (hAB : 0 < A + B) : (1 - q) * A < q * B ↔ A / (A + B) < q := by
  rw [div_lt_iff₀ hAB]; constructor <;> intro h <;> linarith

theorem two_error_le_iff {A B q : ℝ} (hAB : 0 < A + B) : (1 - q) * A ≤ q * B ↔ A / (A + B) ≤ q := by
  rw [div_le_iff₀ hAB]; constructor <;> intro h <;> linarith

theorem lt_ratio_iff {A B q : ℝ} (hAB : 0 < A + B) : q * B < (1 - q) * A ↔ q < A / (A + B) := by
  rw [lt_div_iff₀ hAB]; constructor <;> intro h <;> linarith

theorem le_ratio_iff {A B q : ℝ} (hAB : 0 < A + B) : q * B ≤ (1 - q) * A ↔ q ≤ A / (A + B) := by
  rw [le_div_iff₀ hAB]; constructor <;> intro h <;> linarith

theorem posterior_lt_iff {c₁ c₂ g i : ℝ} (hc : 0 < c₁ + c₂) (hp : 0 < g + i) :
    c₁ * i < c₂ * g ↔ c₁ / (c₁ + c₂) < g / (g + i) := by
  rw [div_lt_div_iff₀ hc hp]; constructor <;> intro h <;> nlinarith

theorem posterior_le_iff {c₁ c₂ g i : ℝ} (hc : 0 < c₁ + c₂) (hp : 0 < g + i) :
    c₁ * i ≤ c₂ * g ↔ c₁ / (c₁ + c₂) ≤ g / (g + i) := by
  rw [div_le_div_iff₀ hc hp]; constructor <;> intro h <;> nlinarith

theorem ratio_le_ratio_iff {a b c d : ℝ} (hab : 0 < a + b) (hcd : 0 < c + d) :
    a / (a + b) ≤ c / (c + d) ↔ a * d ≤ c * b := by
  rw [div_le_div_iff₀ hab hcd]; constructor <;> intro h <;> nlinarith

theorem ratio_lt_ratio_iff {a b c d : ℝ} (hab : 0 < a + b) (hcd : 0 < c + d) :
    a / (a + b) < c / (c + d) ↔ a * d < c * b := by
  rw [div_lt_div_iff₀ hab hcd]; constructor <;> intro h <;> nlinarith

theorem ratio_lt_half_iff {a b : ℝ} (hab : 0 < a + b) : a / (a + b) < 1 / 2 ↔ a < b := by
  rw [div_lt_div_iff₀ hab (by norm_num)]; constructor <;> intro h <;> linarith

theorem ratio_le_half_iff {a b : ℝ} (hab : 0 < a + b) : a / (a + b) ≤ 1 / 2 ↔ a ≤ b := by
  rw [div_le_div_iff₀ hab (by norm_num)]; constructor <;> intro h <;> linarith

theorem half_le_ratio_iff {a b : ℝ} (hab : 0 < a + b) : 1 / 2 ≤ a / (a + b) ↔ b ≤ a := by
  rw [div_le_div_iff₀ (by norm_num) hab]; constructor <;> intro h <;> linarith

theorem half_lt_ratio_iff {a b : ℝ} (hab : 0 < a + b) : 1 / 2 < a / (a + b) ↔ b < a := by
  rw [div_lt_div_iff₀ (by norm_num) hab]; constructor <;> intro h <;> linarith

end Threshold

section Cautious

variable {Ω : Type*}

theorem cautious_le {S : Finset Ω} {p u : Ω → ℝ} {d : ℝ} (hp : ∀ ω ∈ S, 0 ≤ p ω) :
    ∑ ω ∈ S, p ω * min (u ω) d ≤ (∑ ω ∈ S, p ω) * d := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (min_le_right _ _) (hp ω hω)

theorem cautious_eq {S : Finset Ω} {p u : Ω → ℝ} {d : ℝ} (hhigh : ∀ ω ∈ S, d ≤ u ω) :
    ∑ ω ∈ S, p ω * min (u ω) d = (∑ ω ∈ S, p ω) * d := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω hω => by rw [min_eq_right (hhigh ω hω)]

theorem cautious_lt {S : Finset Ω} {p u : Ω → ℝ} {d : ℝ} (hp : ∀ ω ∈ S, 0 ≤ p ω) {ω₀ : Ω} (h₀ : ω₀ ∈ S)
    (hpos : 0 < p ω₀) (hlow : u ω₀ < d) :
    ∑ ω ∈ S, p ω * min (u ω) d < (∑ ω ∈ S, p ω) * d := by
  rw [Finset.sum_mul]
  apply Finset.sum_lt_sum
  · exact fun ω hω => mul_le_mul_of_nonneg_left (min_le_right _ _) (hp ω hω)
  · exact ⟨ω₀, h₀, by rw [min_eq_left hlow.le]; exact mul_lt_mul_of_pos_left hlow hpos⟩

theorem cautious_lt_of_low_high {S : Finset Ω} {p u v : Ω → ℝ} {d : ℝ} (hp : ∀ ω ∈ S, 0 ≤ p ω) {ω₀ : Ω}
    (h₀ : ω₀ ∈ S) (hpos : 0 < p ω₀) (hlow : u ω₀ < d) (hhigh : ∀ ω ∈ S, d ≤ v ω) :
    ∑ ω ∈ S, p ω * min (u ω) d < ∑ ω ∈ S, p ω * min (v ω) d := by
  rw [cautious_eq hhigh]; exact cautious_lt hp h₀ hpos hlow

end Cautious

section Intervals

open Set

theorem affine_nonneg_Icc {lo hi α β : ℝ} (hlh : lo ≤ hi) :
    (∀ θ ∈ Icc lo hi, 0 ≤ α + β * θ) ↔ 0 ≤ α + β * lo ∧ 0 ≤ α + β * hi := by
  refine ⟨fun h => ⟨h lo ⟨le_rfl, hlh⟩, h hi ⟨hlh, le_rfl⟩⟩, fun ⟨h1, h2⟩ θ ⟨hl, hh⟩ => ?_⟩
  rcases le_or_gt 0 β with hβ | hβ
  · nlinarith
  · nlinarith

theorem affine_pos_Icc {lo hi α β : ℝ} (hlh : lo ≤ hi) :
    (∀ θ ∈ Icc lo hi, 0 < α + β * θ) ↔ 0 < α + β * lo ∧ 0 < α + β * hi := by
  refine ⟨fun h => ⟨h lo ⟨le_rfl, hlh⟩, h hi ⟨hlh, le_rfl⟩⟩, fun ⟨h1, h2⟩ θ ⟨hl, hh⟩ => ?_⟩
  rcases le_or_gt 0 β with hβ | hβ
  · nlinarith
  · nlinarith

theorem affine_nonpos_Icc {lo hi α β : ℝ} (hlh : lo ≤ hi) :
    (∀ θ ∈ Icc lo hi, α + β * θ ≤ 0) ↔ α + β * lo ≤ 0 ∧ α + β * hi ≤ 0 := by
  have := affine_nonneg_Icc (α := -α) (β := -β) hlh
  constructor
  · intro h
    have := this.1 fun θ hθ => by linarith [h θ hθ]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · intro ⟨h1, h2⟩ θ hθ
    have := this.2 ⟨by linarith, by linarith⟩ θ hθ
    linarith

theorem sqBand_sub_Iic_iff {m r t : ℝ} (hr : 0 ≤ r) (hmt : m ≤ t) :
    {θ : ℝ | (θ - m) ^ 2 ≤ r} ⊆ Iic t ↔ r ≤ (t - m) ^ 2 := by
  have hs := Real.sqrt_nonneg r
  constructor
  · intro h
    have := h (show m + Real.sqrt r ∈ {θ : ℝ | (θ - m) ^ 2 ≤ r} by
      simp only [Set.mem_setOf_eq, add_sub_cancel_left, Real.sq_sqrt hr, le_refl])
    rw [Set.mem_Iic] at this
    exact (Real.sqrt_le_left (by linarith)).1 (by linarith)
  · intro h θ hθ
    rw [Set.mem_setOf_eq, Real.sq_le hr] at hθ
    have := (Real.sqrt_le_left (by linarith : 0 ≤ t - m)).2 h
    exact Set.mem_Iic.2 (by linarith [hθ.2])

theorem sqBand_sub_Ici_iff {m r t : ℝ} (hr : 0 ≤ r) (htm : t ≤ m) :
    {θ : ℝ | (θ - m) ^ 2 ≤ r} ⊆ Ici t ↔ r ≤ (m - t) ^ 2 := by
  have hs := Real.sqrt_nonneg r
  constructor
  · intro h
    have := h (show m - Real.sqrt r ∈ {θ : ℝ | (θ - m) ^ 2 ≤ r} by
      simp only [Set.mem_setOf_eq, sub_sub_cancel_left, neg_sq, Real.sq_sqrt hr, le_refl])
    rw [Set.mem_Ici] at this
    exact (Real.sqrt_le_left (by linarith)).1 (by linarith)
  · intro h θ hθ
    rw [Set.mem_setOf_eq, Real.sq_le hr] at hθ
    have := (Real.sqrt_le_left (by linarith : 0 ≤ m - t)).2 h
    exact Set.mem_Ici.2 (by linarith [hθ.1])

end Intervals

section Cutoffs

theorem chooser_repr (φ : ℝ → ℝ) (hφ : Chooser φ) (P : Finset ℝ) :
    ∃ c : ℝ, ∃ a : ℝ → ℝ, (∀ t ∈ P, 0 ≤ a t) ∧
      (∀ x ∈ P, φ x = c + ∑ t ∈ P, a t * min x t) ∧
      (∀ y q, q ∈ P → (∀ q' ∈ P, q ≤ q') → y < q →
        ((∑ t ∈ P, a t) - a q) * (q - y) ≤ φ q - φ y) := by
  induction P using Finset.induction_on_min with
  | empty => exact ⟨0, 0, by simp, by simp, by simp⟩
  | insert m Q hmQ ih =>
    obtain ⟨c, a, ha, hrep, hinv⟩ := ih
    have hmQ' : m ∉ Q := fun h => lt_irrefl m (hmQ m h)
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · refine ⟨φ m, 0, by simp, ?_, ?_⟩
      · intro x hx; simp at hx; subst hx; simp
      · intro y q hq _ hyq
        simp at hq; subst hq
        have := hφ.1 hyq.le
        simp; linarith
    · set q0 := Q.min' hne with hq0
      have hq0Q : q0 ∈ Q := Q.min'_mem hne
      have hq0le : ∀ t ∈ Q, q0 ≤ t := fun t ht => Q.min'_le t ht
      have hmq0 : m < q0 := hmQ q0 hq0Q
      set δ := (φ q0 - φ m) / (q0 - m) with hδ
      have hδm : δ * (q0 - m) = φ q0 - φ m := div_mul_cancel₀ _ (by linarith)
      set A := ∑ t ∈ Q, a t with hA
      set d := δ - A with hd
      let a' : ℝ → ℝ := fun t => if t = m then 0 else a t + if t = q0 then d else 0
      have hsum : ∀ g : ℝ → ℝ, ∑ t ∈ insert m Q, a' t * g t =
          ∑ t ∈ Q, a t * g t + d * g q0 := by
        intro g
        rw [sum_insert hmQ']
        have h1 : ∑ t ∈ Q, a' t * g t = ∑ t ∈ Q, (a t * g t + (if t = q0 then d * g t else 0)) := by
          refine sum_congr rfl fun t ht => ?_
          have : t ≠ m := fun h => hmQ' (h ▸ ht)
          simp only [a', this, ↓reduceIte]
          split_ifs <;> ring
        rw [h1, sum_add_distrib, sum_ite_eq' Q q0]
        simp only [hq0Q, ↓reduceIte]
        simp [a']
      have hφq0 : φ q0 = c + A * q0 := by
        rw [hrep q0 hq0Q, hA, sum_mul]
        congr 1
        exact sum_congr rfl fun t ht => by rw [min_eq_left (hq0le t ht)]
      refine ⟨c - d * q0, a', ?_, ?_, ?_⟩
      · intro t ht
        simp only [a']
        split_ifs with h1 h2
        · exact le_refl _
        · subst h2
          have key := hinv m q0 hq0Q hq0le hmq0
          have : (A - a q0) ≤ δ := by
            have hpos : 0 < q0 - m := by linarith
            rw [← hδm] at key
            exact le_of_mul_le_mul_right key hpos
          linarith
        · rcases mem_insert.1 ht with h | h
          · exact absurd h h1
          · simpa using ha t h
      · intro x hx
        rw [hsum (fun t => min x t)]
        rcases mem_insert.1 hx with rfl | hxQ
        · have e1 : ∑ t ∈ Q, a t * min x t = A * x := by
            rw [hA, sum_mul]
            exact sum_congr rfl fun t ht => by rw [min_eq_left (hmQ t ht).le]
          rw [e1, min_eq_left hmq0.le]
          have : φ x = φ q0 - δ * (q0 - x) := by linarith
          rw [this, hφq0, hd]; ring
        · rw [min_eq_right (hq0le x hxQ), hrep x hxQ]; ring
      · intro y q hq hqmin hyq
        have hqm : q = m := le_antisymm (hqmin m (mem_insert_self m Q))
          (by rcases mem_insert.1 hq with h | h
              · exact h.ge
              · exact (hmQ q h).le)
        subst hqm
        have hs := hsum (fun _ => 1)
        simp only [mul_one] at hs
        have ha'm : a' q = 0 := by simp [a']
        rw [hs, ha'm, ← hA, hd, sub_zero]
        have hconc := hφ.2.slope_anti_adjacent (Set.mem_univ y) (Set.mem_univ q0) hyq hmq0
        rw [← hδ] at hconc
        have hpos : 0 < q - y := by linarith
        rw [le_div_iff₀ hpos] at hconc
        linarith

theorem sum_repr {ι : Type*} (S : Finset ι) (w : ι → ℝ) (P : Finset ℝ) (c : ℝ) (a : ℝ → ℝ)
    (Z : ι → ℝ) :
    ∑ i ∈ S, w i * (c + ∑ t ∈ P, a t * min (Z i) t) =
      c * ∑ i ∈ S, w i + ∑ t ∈ P, a t * ∑ i ∈ S, w i * min (Z i) t := by
  simp only [mul_add, sum_add_distrib, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · rw [sum_comm]; exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring

theorem chooser_le_of_breakpoints {ι : Type*} (S : Finset ι) (w : ι → ℝ) (X Y : ι → ℝ)
    (h : ∀ t ∈ S.image X ∪ S.image Y,
      ∑ i ∈ S, w i * min (Y i) t ≤ ∑ i ∈ S, w i * min (X i) t) :
    ∀ φ, Chooser φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i) := by
  intro φ hφ
  obtain ⟨c, a, ha, hrep, -⟩ := chooser_repr φ hφ (S.image X ∪ S.image Y)
  have eX : ∑ i ∈ S, w i * φ (X i) =
      ∑ i ∈ S, w i * (c + ∑ t ∈ S.image X ∪ S.image Y, a t * min (X i) t) :=
    sum_congr rfl fun i hi => by
      rw [hrep (X i) (mem_union_left _ (mem_image_of_mem X hi))]
  have eY : ∑ i ∈ S, w i * φ (Y i) =
      ∑ i ∈ S, w i * (c + ∑ t ∈ S.image X ∪ S.image Y, a t * min (Y i) t) :=
    sum_congr rfl fun i hi => by
      rw [hrep (Y i) (mem_union_right _ (mem_image_of_mem Y hi))]
  rw [eX, eY, sum_repr, sum_repr]
  have hle : ∑ t ∈ S.image X ∪ S.image Y, a t * ∑ i ∈ S, w i * min (Y i) t ≤
      ∑ t ∈ S.image X ∪ S.image Y, a t * ∑ i ∈ S, w i * min (X i) t :=
    sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h t ht) (ha t ht)
  linarith

theorem chooser_le_iff_stopLoss_of_breakpoints {ι : Type*} (S : Finset ι) (w : ι → ℝ) (X Y : ι → ℝ) :
    (∀ φ, Chooser φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i)) ↔
    (∀ t ∈ S.image X ∪ S.image Y,
      ∑ i ∈ S, w i * min (Y i) t ≤ ∑ i ∈ S, w i * min (X i) t) :=
  ⟨fun h t _ => h _ (chooser_min t), chooser_le_of_breakpoints S w X Y⟩

theorem chooser_le_iff_stopLoss {ι : Type*} (S : Finset ι) (w : ι → ℝ) (X Y : ι → ℝ) :
    (∀ φ, Chooser φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i)) ↔
    (∀ t, ∑ i ∈ S, w i * min (Y i) t ≤ ∑ i ∈ S, w i * min (X i) t) :=
  ⟨fun h t => h _ (chooser_min t), fun h => chooser_le_of_breakpoints S w X Y fun t _ => h t⟩

theorem exists_chooser_lt_iff {ι : Type*} (S : Finset ι) (w : ι → ℝ) (X Y : ι → ℝ) :
    (∃ φ, Chooser φ ∧ ∑ i ∈ S, w i * φ (Y i) < ∑ i ∈ S, w i * φ (X i)) ↔
    (∃ t ∈ S.image X ∪ S.image Y,
      ∑ i ∈ S, w i * min (Y i) t < ∑ i ∈ S, w i * min (X i) t) := by
  refine ⟨fun ⟨φ, hφ, hlt⟩ => ?_, fun ⟨t, _, ht⟩ => ⟨_, chooser_min t, ht⟩⟩
  by_contra hno
  push Not at hno
  have := chooser_le_of_breakpoints S w Y X (fun t ht => hno t (by rwa [union_comm])) φ hφ
  linarith

end Cutoffs

end Lex.Chooser
