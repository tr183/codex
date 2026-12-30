import Lex.FiniteLots
import Lex.WeightedSides
import Lex.RetreatRegion

namespace Lex.LinesOfForceAndSearch

open Finset Contract FiniteLots

section Pivot

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {z : ℝ}

theorem weak_of_pivot (hw : ∀ i ∈ P, 0 ≤ w i) (h : ∀ i ∈ P, (y i ≤ x i ∧ x i ≤ z) ∨ (x i ≤ y i ∧ z ≤ x i))
    (hm : ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i) : Weak P w x y := by
  refine weak_iff_caps.2 fun k => ?_
  rcases lt_or_ge k z with hk | hk
  · refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
    rcases h i hi with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact min_le_min_right k h1
    · rw [min_eq_right (hk.le.trans h2)]; exact min_le_right _ _
  · have key : ∑ i ∈ P, w i * (x i - y i) ≤ ∑ i ∈ P, w i * (min (x i) k - min (y i) k) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
      rcases h i hi with ⟨h1, h2⟩ | ⟨h1, -⟩
      · rw [min_eq_left (h2.trans hk), min_eq_left ((h1.trans h2).trans hk)]
      · rcases le_total (y i) k with h3 | h3
        · rw [min_eq_left h3, min_eq_left (h1.trans h3)]
        · rw [min_eq_right h3]
          rcases le_total (x i) k with h4 | h4
          · rw [min_eq_left h4]; linarith
          · rw [min_eq_right h4]; linarith
    simp only [mul_sub, sum_sub_distrib] at key
    linarith

theorem sup_of_pivot (hw : ∀ i ∈ P, 0 ≤ w i) (h : ∀ i ∈ P, (y i ≤ x i ∧ x i ≤ z) ∨ (x i ≤ y i ∧ z ≤ x i))
    (hm : ∑ i ∈ P, w i * y i < ∑ i ∈ P, w i * x i) : Sup P w x y :=
  ⟨weak_of_pivot hw h hm.le, id, chooser_id, hm⟩

end Pivot

theorem prefers_iff_of_value {W : World} {C : Contract W} {l l' : C.Law} {D : (ℝ → ℝ) → ℝ} {k : ℝ} (hk : 0 < k)
    (h : ∀ᶠ T in Filter.atTop, ∀ φ, C.value T φ l - C.value T φ l' = k * D φ) : C.Prefers l l' ↔ ∀ φ, Chooser φ → 0 ≤ D φ :=
  (RetreatRegion.prefers_iff_of_eq (D := fun φ => k * D φ) h).trans
    (forall₂_congr fun _ _ => ⟨fun h => by by_contra hc; exact absurd h (not_le.2 (mul_neg_of_pos_of_neg hk (not_le.1 hc))),
      fun h => mul_nonneg hk.le h⟩)

section Withdrawal

variable {w c f n t : ℝ}

def lotGain (w c f n t : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (φ w - φ (w - f)) - (n * (1 - t) * (φ w - φ (w - f)) + n * t * (φ w - φ (w - c)))

theorem smaller_loss {φ : ℝ → ℝ} (hφ : Chooser φ) (hc : 0 < c) (hcf : c ≤ f) :
    f * (φ w - φ (w - c)) ≤ c * (φ w - φ (w - f)) := by
  have hf : 0 < f := hc.trans_le hcf
  have hj := Chooser.jensen2 hφ (p := c / f) (a := w - f) (b := w) (by positivity) ((div_le_one hf).2 hcf)
  have e : c / f * (w - f) + (1 - c / f) * w = w - c := by field_simp; ring
  rw [e] at hj
  have h2 : f * (c / f * φ (w - f) + (1 - c / f) * φ w) = c * φ (w - f) + (f - c) * φ w := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hj hf.le]

theorem withdrawal_iff (hc : 0 < c) (hcf : c ≤ f) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    (∀ φ, Chooser φ → 0 ≤ lotGain w c f n t φ) ↔ n * (t * c + (1 - t) * f) ≤ f := by
  have hf : 0 < f := hc.trans_le hcf
  constructor
  · intro h
    have := h id chooser_id
    simp only [lotGain, id] at this
    linarith
  · intro h φ hφ
    have h1 := smaller_loss (w := w) hφ hc hcf
    have h2 : 0 ≤ φ w - φ (w - f) := sub_nonneg.2 (hφ.1 (by linarith))
    have h3 : f * lotGain w c f n t φ ≥ (f - n * (t * c + (1 - t) * f)) * (φ w - φ (w - f)) := by
      unfold lotGain
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hn ht)]
    have h4 : 0 ≤ (f - n * (t * c + (1 - t) * f)) * (φ w - φ (w - f)) := mul_nonneg (by linarith) h2
    exact nonneg_of_mul_nonneg_right (by linarith) hf

theorem fought_fewer (hc : 0 ≤ c) (hf : 0 < f) (hn : 0 ≤ n) (ht : 0 ≤ t) (h : n * (t * c + (1 - t) * f) ≤ f) : n * (1 - t) ≤ 1 := by
  have h1 : n * (1 - t) * f ≤ 1 * f := by nlinarith [mul_nonneg (mul_nonneg hn ht) hc]
  exact le_of_mul_le_mul_right h1 hf

theorem dearer_never (hf : 0 ≤ f) (hcf : f < c) (hn : 0 < n) (ht : 0 < t) : ¬ ∀ φ, Chooser φ → 0 ≤ lotGain w c f n t φ := by
  intro h
  have := h _ (chooser_min (w - f))
  simp only [lotGain, min_self] at this
  rw [min_eq_right (by linarith : w - f ≤ w), min_eq_left (by linarith : w - c ≤ w - f)] at this
  nlinarith [mul_pos (mul_pos hn ht) (sub_pos.2 hcf)]

def sidesGain (w m d k a n t : ℝ) (φ : ℝ → ℝ) : ℝ :=
  k * (φ w - φ (w - a)) - (n * (1 - t) * (k * (φ w - φ (w - a))) + n * t * (m * (φ w - φ (w - d))))

theorem sides_iff {m d k a : ℝ} (hd : 0 < d) (hda : d ≤ a) (hm : 0 ≤ m) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    (∀ φ, Chooser φ → 0 ≤ sidesGain w m d k a n t φ) ↔ n * (t * (m * d) + (1 - t) * (k * a)) ≤ k * a := by
  have ha : 0 < a := hd.trans_le hda
  constructor
  · intro h
    have := h id chooser_id
    simp only [sidesGain, id] at this
    linarith
  · intro h φ hφ
    have h1 := smaller_loss (w := w) hφ hd hda
    have h2 : 0 ≤ φ w - φ (w - a) := sub_nonneg.2 (hφ.1 (by linarith))
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hn ht) hm)
    have h4 : 0 ≤ (k * a - n * (t * (m * d) + (1 - t) * (k * a))) * (φ w - φ (w - a)) := mul_nonneg (by linarith) h2
    have h5 : a * sidesGain w m d k a n t φ ≥ (k * a - n * (t * (m * d) + (1 - t) * (k * a))) * (φ w - φ (w - a)) := by
      unfold sidesGain
      linarith
    exact nonneg_of_mul_nonneg_right (by linarith) ha

theorem sides_fewer {m d k a : ℝ} (hd : 0 ≤ d) (hm : 0 ≤ m) (hk : 0 < k) (ha : 0 < a) (hn : 0 ≤ n) (ht : 0 ≤ t)
    (h : n * (t * (m * d) + (1 - t) * (k * a)) ≤ k * a) : n * (1 - t) ≤ 1 := by
  have h0 := mul_nonneg (mul_nonneg hn ht) (mul_nonneg hm hd)
  have h1 : n * (1 - t) * (k * a) ≤ 1 * (k * a) := by linarith
  exact le_of_mul_le_mul_right h1 (mul_pos hk ha)

theorem withdrawal_prefers_iff {W : World} {C : Contract W} {lot stand : C.Law} {k : ℝ} (hk : 0 < k)
    (h : ∀ᶠ T in Filter.atTop, ∀ φ, C.value T φ lot - C.value T φ stand = k * lotGain w c f n t φ)
    (hc : 0 < c) (hcf : c ≤ f) (hn : 0 ≤ n) (ht : 0 ≤ t) : C.Prefers lot stand ↔ n * (t * c + (1 - t) * f) ≤ f :=
  (prefers_iff_of_value hk h).trans (withdrawal_iff hc hcf hn ht)

theorem withdrawal_example : (∀ φ, Chooser φ → 0 ≤ lotGain w 3 4 1 (1 / 2) φ) ∧ ¬ ∀ φ, Chooser φ → 0 ≤ lotGain w 3 4 3 (1 / 2) φ := by
  rw [withdrawal_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    withdrawal_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Withdrawal

section Search

variable {w p q r H D A : ℝ}

def cases (p q r : ℝ) : Fin 3 → ℝ := ![p, q, r]

def lev (w H D A t : ℝ) : Fin 3 → ℝ := ![w - (1 - t) * H, w - t * (D + A), w - t * D]

def Left (w p q r H D A t : ℝ) : Prop := ∀ u ∈ Set.Icc (0 : ℝ) 1, ¬ Sup univ (cases p q r) (lev w H D A u) (lev w H D A t)

theorem total (t : ℝ) : ∑ i, cases p q r i * lev w H D A t i =
    p * (w - H) + q * w + r * w + t * (p * H - q * (D + A) - r * D) := by
  simp only [cases, lev, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

theorem cases_nonneg (hp : 0 < p) (hq : 0 < q) (hr : 0 ≤ r) (i : Fin 3) : 0 ≤ cases p q r i := by
  fin_cases i
  exacts [hp.le, hq.le, hr]

theorem lower_of_sup {t u : ℝ} (hS : p * H - q * (D + A) - r * D < 0) (h : Sup univ (cases p q r) (lev w H D A u) (lev w H D A t)) : u < t := by
  have h1 := h.1.mean
  rw [total, total] at h1
  rcases lt_trichotomy u t with h2 | rfl | h2
  · exact h2
  · exact absurd h not_sup_self
  · nlinarith

theorem capped (t k : ℝ) : ∑ i, cases p q r i * min (lev w H D A t i) k =
    p * min (w - (1 - t) * H) k + q * min (w - t * (D + A)) k + r * min (w - t * D) k := by
  simp only [cases, lev, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]

theorem left_iff_named (hp : 0 < p) (hq : 0 < q) (hr : 0 ≤ r) (hH : 0 < H) (hD : 0 < D) (hA : 0 ≤ A)
    (hS : p * H - q * (D + A) - r * D < 0) (hpq : p * H ≤ q * (D + A)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Left w p q r H D A t ↔ t ≤ H / (H + D + A) := by
  have hs : 0 < H + D + A := by linarith
  constructor
  · intro h
    by_contra hc
    have hc := not_le.1 hc
    set T := H / (H + D + A) with hT
    have eT : T * (H + D + A) = H := div_mul_cancel₀ _ hs.ne'
    have hT0 : 0 ≤ T := by positivity
    refine h T ⟨hT0, hc.le.trans ht.2⟩ ⟨weak_iff_caps.2 fun k => ?_, id, chooser_id, ?_⟩
    · rw [capped, capped]
      have h3 : min (w - t * D) k ≤ min (w - T * D) k := min_le_min_right k (by nlinarith)
      have e : w - (1 - T) * H = w - T * (D + A) := by linarith
      have key : p * (min (w - (1 - t) * H) k - min (w - (1 - T) * H) k) ≤ q * (min (w - T * (D + A)) k - min (w - t * (D + A)) k) := by
        rw [e]
        have h0 : w - T * (D + A) ≤ w - (1 - t) * H := by rw [← e]; nlinarith
        have h0' : w - t * (D + A) ≤ w - T * (D + A) := by nlinarith [mul_nonneg (sub_nonneg.2 hc.le) (by linarith : 0 ≤ D + A)]
        rcases le_total k (w - T * (D + A)) with hk | hk
        · rw [min_eq_right (hk.trans h0), min_eq_right hk, sub_self, mul_zero]
          exact mul_nonneg hq.le (sub_nonneg.2 (min_le_right _ _))
        · rw [min_eq_left hk, min_eq_left (h0'.trans hk)]
          have h5 : min (w - (1 - t) * H) k ≤ w - (1 - t) * H := min_le_left _ _
          nlinarith [mul_le_mul_of_nonneg_left h5 hp.le, mul_le_mul_of_nonneg_left hpq (sub_nonneg.2 hc.le)]
      nlinarith [mul_le_mul_of_nonneg_left h3 hr]
    · show ∑ i, cases p q r i * lev w H D A t i < ∑ i, cases p q r i * lev w H D A T i
      rw [total, total]; nlinarith
  · intro h u _ hs'
    have hut := lower_of_sup hS hs'
    have ht' : t * (H + D + A) ≤ H := (le_div_iff₀ hs).1 h
    have hA' : 0 ≤ t * A := mul_nonneg ht.1 hA
    have h1 := weak_iff_caps.1 hs'.1 (w - (1 - t) * H)
    rw [capped, capped, min_self, min_eq_left (by nlinarith : w - (1 - u) * H ≤ w - (1 - t) * H),
      min_eq_right (by nlinarith : w - (1 - t) * H ≤ w - t * D), min_eq_right (by nlinarith : w - (1 - t) * H ≤ w - t * (D + A))] at h1
    have h2 : min (w - u * (D + A)) (w - (1 - t) * H) ≤ w - (1 - t) * H := min_le_right _ _
    have h3 : min (w - u * D) (w - (1 - t) * H) ≤ w - (1 - t) * H := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_left h2 hq.le, mul_le_mul_of_nonneg_left h3 hr, mul_pos (mul_pos hp hH) (sub_pos.2 hut)]

theorem none_superior (hq : 0 < q) (hr : 0 ≤ r) (hH : 0 < H) (hD : 0 < D)
    (hS : p * H - q * (D + A) - r * D < 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (h1 : H ≤ t * (D + A))
    (h2 : p * (t * H) ≤ q * (t * (D + A) - (1 - t) * H)) :
    Sup univ (cases p q r) (lev w H D A 0) (lev w H D A t) := by
  refine ⟨weak_iff_caps.2 fun k => ?_, id, chooser_id, ?_⟩
  · rw [capped, capped]
    simp only [sub_zero, one_mul, zero_mul]
    have htH : 0 < t * H := mul_pos ht hH
    have hsH : 0 ≤ (1 - t) * H := mul_nonneg (by linarith) hH.le
    have e : (1 - t) * H = H - t * H := by ring
    have h3 : r * min (w - t * D) k ≤ r * min w k :=
      mul_le_mul_of_nonneg_left (min_le_min_right k (by linarith [mul_pos ht hD])) hr
    have h4 : q * min (w - t * (D + A)) k ≤ q * min w k :=
      mul_le_mul_of_nonneg_left (min_le_min_right k (by linarith)) hq.le
    have h5 : q * min (w - t * (D + A)) k ≤ q * (w - t * (D + A)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hq.le
    rcases le_total k (w - H) with hk | hk
    · rw [min_eq_right hk, min_eq_right (by linarith : k ≤ w - (1 - t) * H)]; linarith
    · rw [min_eq_left hk]
      rcases le_total k (w - (1 - t) * H) with hk' | hk'
      · rw [min_eq_right hk']
        have e1 : min w k = k := min_eq_right (by linarith)
        rw [e1] at h3 h4 ⊢
        have key : p * (k - (w - H)) ≤ q * (k - (w - t * (D + A))) := by
          rcases le_total p q with h | h
          · calc p * (k - (w - H)) ≤ q * (k - (w - H)) := mul_le_mul_of_nonneg_right h (by linarith)
              _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hq.le
          · have h6 := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hk')
            nlinarith
        linarith
      · rw [min_eq_left hk']
        have e1 : q * (w - (1 - t) * H) ≤ q * min w k := mul_le_mul_of_nonneg_left (le_min (by linarith) hk') hq.le
        linarith
  · show ∑ i, cases p q r i * lev w H D A t i < ∑ i, cases p q r i * lev w H D A 0 i
    rw [total, total]; nlinarith

theorem search_example : Sup univ (cases (3 / 10) (1 / 4) (9 / 20)) (lev w 3 2 6 0) (lev w 3 2 6 (3 / 5)) :=
  none_superior (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem search_example_range {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : Left w (3 / 10) (1 / 4) (9 / 20) 3 2 6 t ↔ t ≤ 3 / 11 := by
  rw [left_iff_named (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht]
  norm_num

theorem search_justified_iff {W : World} {C : Contract W} {law : ℝ → C.Law} (hf : C.feasible = law '' Set.Icc 0 1)
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      OnLots C (C.welfare (law u)) (C.welfare (law t)) univ (cases p q r) (lev w H D A u) (lev w H D A t))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : C.Justified (law t) ↔ Left w p q r H D A t := by
  constructor
  · exact fun hj u hu hs => hj.2 _ (by rw [hf]; exact ⟨u, hu, rfl⟩) ((FiniteLots.superior_iff (h u hu t ht)).2 hs)
  · refine fun hl => ⟨by rw [hf]; exact ⟨t, ht, rfl⟩, fun k hk hs => ?_⟩
    rw [hf] at hk
    obtain ⟨u, hu, rfl⟩ := hk
    exact hl u hu ((FiniteLots.superior_iff (h u hu t ht)).1 hs)

end Search

section Intervention

variable {W : World} {C : Contract W} {u v : C.State → W.Being → ℝ} {F P : C.State → Finset W.Being} {a b q H D : ℝ}

theorem intervene_iff (h : WeightedSides.Sides C u v F P (a - (1 - q) * D) b a (b - q * H)) (hF : 0 < WeightedSides.mass C F)
    (h1 : 0 < (1 - q) * D) (h2 : 0 ≤ q * H) :
    PrefersP C u v ↔ b - q * H ≤ a - (1 - q) * D ∧
      WeightedSides.mass C F * ((1 - q) * D) ≤ WeightedSides.mass C P * (min b a - b + q * H) := by
  rw [WeightedSides.Sides.prefersP_iff h hF (by linarith) (by linarith)]
  rw [show a - (a - (1 - q) * D) = (1 - q) * D by ring, show min b a - (b - q * H) = min b a - b + q * H by ring]

theorem abstain_iff (h : WeightedSides.Sides C v u P F (b - q * H) a b (a - (1 - q) * D)) (hP : 0 < WeightedSides.mass C P)
    (h1 : 0 ≤ (1 - q) * D) (h2 : 0 < q * H) :
    PrefersP C v u ↔ a - (1 - q) * D ≤ b - q * H ∧
      WeightedSides.mass C P * (q * H) ≤ WeightedSides.mass C F * (min a b - a + (1 - q) * D) := by
  rw [WeightedSides.Sides.prefersP_iff h hP (by linarith) (by linarith)]
  rw [show b - (b - q * H) = q * H by ring, show min a b - (a - (1 - q) * D) = min a b - a + (1 - q) * D by ring]

end Intervention

section Holders

variable {w p r c H : ℝ}

def holderGain (w p r c H : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (p * φ (w - H) + (1 - p) * φ w) - (r * φ (w - c - H) + (1 - r) * φ (w - c))

theorem one_holder_iff (hr : 0 ≤ r) (hrp : r ≤ p) (hp : p ≤ 1) (hc : 0 ≤ c) (hH : 0 < H) :
    (∀ φ, Chooser φ → 0 ≤ holderGain w p r c H φ) ↔ (p - r) * H ≤ p * c := by
  have hp0 : 0 ≤ p := hr.trans hrp
  constructor
  · intro h
    rcases le_total H c with hle | hle
    · nlinarith [mul_le_mul_of_nonneg_left hle hp0, mul_nonneg hr hH.le]
    · have := h _ (chooser_min (w - c))
      simp only [holderGain, min_self] at this
      rw [min_eq_left (by linarith : w - H ≤ w - c), min_eq_right (by linarith : w - c ≤ w),
        min_eq_left (by linarith : w - c - H ≤ w - c)] at this
      nlinarith
  · intro h φ hφ
    unfold holderGain
    have m1 : φ (w - c) ≤ φ w := hφ.1 (by linarith)
    have m2 : φ (w - c - H) ≤ φ (w - H) := hφ.1 (by linarith)
    rcases le_total H c with hle | hle
    · have m3 : φ (w - c) ≤ φ (w - H) := hφ.1 (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.2 hrp) (sub_nonneg.2 m3), mul_nonneg hr (sub_nonneg.2 m2), mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 m1)]
    · rcases hc.eq_or_lt with h0 | h0
      · subst h0
        have : p = r := le_antisymm (by nlinarith) hrp
        subst this
        rw [sub_zero]; exact (sub_self _).ge

      have key : c * (φ (w - c) - φ (w - H)) ≤ (H - c) * (φ (w - H) - φ (w - c - H)) := by
        have hj := Chooser.jensen2 hφ (p := (H - c) / H) (a := w - c - H) (b := w - c) (div_nonneg (by linarith) hH.le)
          ((div_le_one hH).2 (by linarith))
        have e : (H - c) / H * (w - c - H) + (1 - (H - c) / H) * (w - c) = w - H := by field_simp; ring
        rw [e] at hj
        have e2 : H * ((H - c) / H * φ (w - c - H) + (1 - (H - c) / H) * φ (w - c)) = (H - c) * φ (w - c - H) + c * φ (w - c) := by
          field_simp; ring
        nlinarith [mul_le_mul_of_nonneg_left hj hH.le]
      have m4 : φ (w - H) ≤ φ (w - c) := hφ.1 (by linarith)
      have h5 : c * ((p - r) * (φ (w - c) - φ (w - H))) ≤ c * (r * (φ (w - H) - φ (w - c - H))) := by
        have h6 : (p - r) * (H - c) ≤ r * c := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left key (sub_nonneg.2 hrp), mul_le_mul_of_nonneg_right h6 (sub_nonneg.2 m2)]
      have h7 := le_of_mul_le_mul_left h5 h0
      nlinarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 m1)]

theorem one_holder_superior {W : World} {C : Contract W} {one quorum : C.Law} {k : ℝ} (hk : 0 < k)
    (h : ∀ᶠ T in Filter.atTop, ∀ φ, C.value T φ one - C.value T φ quorum = k * holderGain w p r c H φ)
    (hr : 0 ≤ r) (hrp : r ≤ p) (hp : p < 1) (hc : 0 < c) (hH : 0 < H) : C.Superior one quorum ↔ (p - r) * H ≤ p * c := by
  have hiff := (prefers_iff_of_value hk h).trans (one_holder_iff (w := w) hr hrp hp.le hc.le hH)
  refine ⟨fun hs => hiff.1 hs.1, fun hle => ⟨hiff.2 hle, id, chooser_id, h.mono fun T hT => ?_⟩⟩
  have h1 := hT id
  have h2 : 0 < holderGain w p r c H id := by
    simp only [holderGain, id]
    nlinarith [mul_pos (sub_pos.2 hp) hc]
  nlinarith [mul_pos hk h2]

theorem one_holder_alone {W : World} {C : Contract W} {one quorum : C.Law} {k : ℝ} (hf : C.feasible = {one, quorum}) (hk : 0 < k)
    (h : ∀ᶠ T in Filter.atTop, ∀ φ, C.value T φ one - C.value T φ quorum = k * holderGain w p r c H φ)
    (hr : 0 ≤ r) (hrp : r ≤ p) (hp : p < 1) (hc : 0 < c) (hH : 0 < H) : {l | C.Justified l} = {one} ↔ (p - r) * H ≤ p * c := by
  rw [← one_holder_superior hk h hr hrp hp hc hH]
  have hone : one ∈ C.feasible := by rw [hf]; exact Or.inl rfl
  have hq : quorum ∈ C.feasible := by rw [hf]; exact Or.inr rfl
  constructor
  · intro e
    by_contra hn
    have hj : C.Justified quorum := by
      refine ⟨hq, fun l hl hs => ?_⟩
      rw [hf] at hl
      rcases hl with rfl | hl
      · exact hn hs
      · rw [Set.mem_singleton_iff.1 hl] at hs; exact superior_irrefl _ hs
    have h1 : quorum = one := by
      have : quorum ∈ {l | C.Justified l} := hj
      rw [e] at this; exact this
    obtain ⟨T, hT⟩ := h.exists
    have h2 := hT id
    rw [h1, sub_self] at h2
    have h3 : holderGain w p r c H id = p * c - (p - r) * H + (1 - p) * c := by simp only [holderGain, id]; ring
    have h4 : (p - r) * H = p * c + (1 - p) * c := by
      have := (mul_eq_zero.1 h2.symm).resolve_left hk.ne'
      linarith

    have h5 := hT fun z => min z (w - c)
    rw [h1, sub_self] at h5
    have h6 := (mul_eq_zero.1 h5.symm).resolve_left hk.ne'
    have hcH : c < H := by nlinarith [mul_nonneg hr hH.le]
    simp only [holderGain, min_self] at h6
    rw [min_eq_left (by linarith : w - H ≤ w - c), min_eq_right (by linarith : w - c ≤ w),
      min_eq_left (by linarith : w - c - H ≤ w - c)] at h6
    nlinarith [mul_pos (sub_pos.2 hp) hc]
  · intro hs
    ext l
    constructor
    · intro hl
      have h1 : l ∈ ({one, quorum} : Set C.Law) := hf ▸ hl.1
      rcases h1 with rfl | h1
      · rfl
      · rw [Set.mem_singleton_iff.1 h1] at hl; exact absurd hs (hl.2 one hone)
    · rintro rfl
      refine ⟨hone, fun l' hl' h' => ?_⟩
      rw [hf] at hl'
      rcases hl' with rfl | h1
      · exact superior_irrefl _ h'
      · rw [Set.mem_singleton_iff.1 h1] at h'
        obtain ⟨φ, hφ, h2⟩ := hs.2
        obtain ⟨T, h3, h4⟩ := (h2.and h'.1).exists
        exact absurd (h4 φ hφ) (not_le.2 h3)

theorem several_levels : ¬ ((1 / 2 - 3 / 10 : ℝ) * (13 / 5) ≤ 1 / 2 * 1) ∧
    ∀ φ, Chooser φ → 0 ≤ holderGain 0 (1 / 2) (3 / 10) 1 (13 / 5) φ + holderGain (8 / 5) (1 / 2) (3 / 10) 1 (13 / 5) φ := by
  refine ⟨by norm_num, fun φ hφ => ?_⟩

  have h1 := Chooser.secant_le' hφ (x₁ := -18 / 5) (y₁ := -13 / 5) (x₂ := -13 / 5) (y₂ := -2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 := Chooser.secant_le' hφ (x₁ := -13 / 5) (y₁ := -2) (x₂ := -2) (y₂ := -1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h3 := Chooser.secant_le' hφ (x₁ := -2) (y₁ := -1) (x₂ := -1) (y₂ := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h4 := Chooser.secant_le' hφ (x₁ := -1) (y₁ := 0) (x₂ := 0) (y₂ := 3 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h5 := Chooser.secant_le' hφ (x₁ := 0) (y₁ := 3 / 5) (x₂ := 3 / 5) (y₂ := 8 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have m1 : φ (3 / 5) ≤ φ (8 / 5) := hφ.1 (by norm_num)
  norm_num [holderGain] at *
  linarith

end Holders

end Lex.LinesOfForceAndSearch
