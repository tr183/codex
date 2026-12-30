import Lex.FiniteLots
import Lex.Revision.Art36APG

namespace Lex.BareExactLines

open Contract Finset

section Band

structure Peaked (S : Set ℝ) (f : ℝ → ℝ) (m : ℝ) : Prop where
  concave : ConcaveOn ℝ S f
  mem : m ∈ S
  best : ∀ t ∈ S, t ≠ m → f t < f m

variable {S : Set ℝ} {f : ℝ → ℝ} {m t d : ℝ}

theorem Peaked.nearer (h : Peaked S f m) (ht : t ∈ S) (hd : (t < d ∧ d ≤ m) ∨ (m ≤ d ∧ d < t)) : f t < f d := by
  have htm : t ≠ m := by rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro e <;> linarith
  have hb := h.best t ht htm
  have hne : m - t ≠ 0 := sub_ne_zero.2 htm.symm
  have h0 : 0 < (d - t) / (m - t) := by
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have h1 : 0 ≤ (m - d) / (m - t) := by
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  have hs : (m - d) / (m - t) + (d - t) / (m - t) = 1 := by field_simp; ring
  have hc := h.concave.2 ht h.mem h1 h0.le hs
  simp only [smul_eq_mul] at hc
  rw [show (m - d) / (m - t) * t + (d - t) / (m - t) * m = d by field_simp; ring] at hc
  have e : (m - d) / (m - t) * f t + (d - t) / (m - t) * f t = f t := by rw [← add_mul, hs, one_mul]
  have := mul_lt_mul_of_pos_left hb h0
  linarith

variable {ι J : Type*} {F : ι → ℝ → ℝ} {M : ι → ℝ}

theorem band_unbeaten (h : ∀ i, Peaked S (F i) (M i)) {i₀ i₁ : ι} (h0 : M i₀ ≤ d) (h1 : d ≤ M i₁) {P : Finset J} {p x : J → ℝ}
    (hp : ∀ j ∈ P, 0 ≤ p j) (hs : ∑ j ∈ P, p j = 1) (hx : ∀ j ∈ P, x j ∈ S) :
    ¬ ((∀ i, F i d ≤ ∑ j ∈ P, p j * F i (x j)) ∧ ∃ i, F i d < ∑ j ∈ P, p j * F i (x j)) := by
  rintro ⟨hall, i₂, hi₂⟩
  have hJ : ∀ i, ∑ j ∈ P, p j * F i (x j) ≤ F i (∑ j ∈ P, p j * x j) := fun i => by
    have := (h i).concave.le_map_sum hp hs hx
    simpa only [smul_eq_mul] using this
  have hm : ∑ j ∈ P, p j * x j ∈ S := by
    have := (h i₀).concave.1.sum_mem hp hs hx
    simpa only [smul_eq_mul] using this
  rcases lt_trichotomy (∑ j ∈ P, p j * x j) d with hlt | he | hlt
  · exact absurd ((hall i₁).trans (hJ i₁)) (not_le.2 ((h i₁).nearer hm (Or.inl ⟨hlt, h1⟩)))
  · have := hJ i₂
    rw [he] at this
    exact absurd hi₂ (not_lt.2 this)
  · exact absurd ((hall i₀).trans (hJ i₀)) (not_le.2 ((h i₀).nearer hm (Or.inr ⟨h0, hlt⟩)))

theorem band_iff [Finite ι] [Nonempty ι] (h : ∀ i, Peaked S (F i) (M i)) (hD : d ∈ S) :
    (∀ t ∈ S, ¬ ((∀ i, F i d ≤ F i t) ∧ ∃ i, F i d < F i t)) ↔ (∃ i, M i ≤ d) ∧ ∃ i, d ≤ M i := by
  constructor
  · intro hn
    constructor
    · by_contra hc
      push Not at hc
      obtain ⟨i₀, hi₀⟩ := Finite.exists_min M
      have hall : ∀ i, F i d < F i (M i₀) := fun i => (h i).nearer hD (Or.inl ⟨hc i₀, hi₀ i⟩)
      exact hn _ (h i₀).mem ⟨fun i => (hall i).le, i₀, hall i₀⟩
    · by_contra hc
      push Not at hc
      obtain ⟨i₀, hi₀⟩ := Finite.exists_max M
      have hall : ∀ i, F i d < F i (M i₀) := fun i => (h i).nearer hD (Or.inr ⟨hi₀ i, hc i₀⟩)
      exact hn _ (h i₀).mem ⟨fun i => (hall i).le, i₀, hall i₀⟩
  · rintro ⟨⟨i₀, h0⟩, i₁, h1⟩ t ht
    have := band_unbeaten (P := {()}) (p := fun _ => (1 : ℝ)) (x := fun _ => t) h h0 h1 (fun _ _ => zero_le_one) (by simp) (fun _ _ => ht)
    simpa using this

end Band

section Suffering

variable {ι : Type*} {P : Finset ι} {w p q : ι → ℝ} {a : ℝ}

theorem weak_iff_max : FiniteLots.Weak P w (fun i => -q i) (fun i => -p i) ↔ ∀ t, ∑ i ∈ P, w i * max (q i) t ≤ ∑ i ∈ P, w i * max (p i) t := by
  have e : ∀ (r : ι → ℝ) t, ∑ i ∈ P, w i * min (-r i) (-t) = -∑ i ∈ P, w i * max (r i) t := fun r t => by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [min_neg_neg]; ring
  rw [FiniteLots.weak_iff_caps]
  constructor
  · intro h t
    have := h (-t)
    rw [e, e] at this; linarith
  · intro h k
    have := h (-k)
    have h1 := e p (-k)
    have h2 := e q (-k)
    rw [neg_neg] at h1 h2
    linarith

theorem sum_max_low {r : ι → ℝ} (hr : ∀ i ∈ P, 0 ≤ r i) {t : ℝ} (ht : t ≤ 0) : ∑ i ∈ P, w i * max (r i) t = ∑ i ∈ P, w i * r i :=
  sum_congr rfl fun i hi => by rw [max_eq_left (ht.trans (hr i hi))]

theorem spares_iff (ha : 0 < a) (hw : ∀ i ∈ P, 0 ≤ w i) (hp : ∀ i ∈ P, p i = 0 ∨ p i = a) (hq : ∀ i ∈ P, 0 ≤ q i) :
    FiniteLots.Weak P w (fun i => -q i) (fun i => -p i) ↔ (∀ i ∈ P, 0 < w i → q i ≤ a) ∧ ∑ i ∈ P, w i * q i ≤ ∑ i ∈ P, w i * p i := by
  have hp0 : ∀ i ∈ P, 0 ≤ p i := fun i hi => by rcases hp i hi with h | h <;> rw [h]; exact ha.le
  have hpa : ∀ i ∈ P, p i ≤ a := fun i hi => by rcases hp i hi with h | h <;> rw [h]; exact ha.le
  rw [weak_iff_max]
  constructor
  · intro h
    constructor
    · have h1 : ∑ i ∈ P, w i * (max (q i) a - a) ≤ 0 := by
        have h2 := h a
        have h3 : ∑ i ∈ P, w i * max (p i) a = ∑ i ∈ P, w i * a := sum_congr rfl fun i hi => by rw [max_eq_right (hpa i hi)]
        simp only [mul_sub, sum_sub_distrib]; linarith
      intro i hi hwi
      by_contra hn
      rw [not_le] at hn
      have h2 : 0 < ∑ i ∈ P, w i * (max (q i) a - a) := sum_pos' (fun j hj => mul_nonneg (hw j hj) (by linarith [le_max_right (q j) a]))
        ⟨i, hi, mul_pos hwi (by rw [max_eq_left hn.le]; linarith)⟩
      linarith
    · have h2 := h 0
      rwa [sum_max_low hq le_rfl, sum_max_low hp0 le_rfl] at h2
  · rintro ⟨h1, h2⟩ t
    rcases le_or_gt a t with hat | hat
    · refine sum_le_sum fun i hi => ?_
      rcases (hw i hi).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (by rw [max_eq_right ((h1 i hi h0).trans hat)]; exact le_max_right _ _) h0.le
    rcases le_or_gt t 0 with ht | ht
    · rwa [sum_max_low hq ht, sum_max_low hp0 ht]
    · refine le_of_mul_le_mul_left ?_ ha
      have h3 : a * ∑ i ∈ P, w i * max (p i) t = ∑ i ∈ P, w i * (a * t) + (a - t) * ∑ i ∈ P, w i * p i := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        rcases hp i hi with h | h
        · rw [h, max_eq_right ht.le]; ring
        · rw [h, max_eq_left hat.le]; ring
      have h4 : a * ∑ i ∈ P, w i * max (q i) t ≤ ∑ i ∈ P, w i * (a * t) + (a - t) * ∑ i ∈ P, w i * q i := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun i hi => ?_
        rcases (hw i hi).eq_or_lt with h0 | h0
        · simp [← h0]
        · have h5 : a * max (q i) t ≤ a * t + (a - t) * q i := by
            rcases max_choice (q i) t with e | e <;> rw [e]
            · nlinarith [h1 i hi h0]
            · nlinarith [hq i hi]
          nlinarith
      have h5 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hat.le)
      linarith

theorem worst_iff (ha : 0 < a) (hw : ∀ i ∈ P, 0 ≤ w i) (hp : ∀ i ∈ P, p i = 0 ∨ p i = a) (hq : ∀ i ∈ P, 0 ≤ q i) {m : ℝ}
    (hm : ∑ i ∈ P, w i * p i = a * m) :
    FiniteLots.Weak P w (fun i => -p i) (fun i => -q i) ↔
      ∃ c : ι → ℝ, (∀ i ∈ P, 0 ≤ c i ∧ c i ≤ w i) ∧ ∑ i ∈ P, c i = m ∧ a * m ≤ ∑ i ∈ P, c i * q i := by
  classical
  have hp0 : ∀ i ∈ P, 0 ≤ p i := fun i hi => by rcases hp i hi with h | h <;> rw [h]; exact ha.le
  have hm0 : 0 ≤ m := by
    have h1 : 0 ≤ a * m := hm ▸ sum_nonneg fun i hi => mul_nonneg (hw i hi) (hp0 i hi)
    exact nonneg_of_mul_nonneg_right h1 ha
  rw [weak_iff_max]
  constructor
  · intro h

    have hmW : m ≤ ∑ i ∈ P, w i := by
      refine le_of_mul_le_mul_left ?_ ha
      rw [← hm, mul_sum]
      exact sum_le_sum fun i hi => by rcases hp i hi with h | h <;> rw [h] <;> nlinarith [hw i hi]
    let V : Finset ℝ := (insert 0 (P.image q)).filter fun t => 0 ≤ t ∧ m ≤ ∑ i ∈ P.filter (fun i => t ≤ q i), w i
    have hV : V.Nonempty := ⟨0, mem_filter.2 ⟨mem_insert_self _ _, le_rfl, by rwa [filter_true_of_mem fun i hi => hq i hi]⟩⟩
    obtain ⟨-, ht0, htm⟩ := mem_filter.1 (V.max'_mem hV)
    set t := V.max' hV with ht
    set B := P.filter fun i => t < q i with hB
    set E := P.filter fun i => q i = t with hE
    have hBm : ∑ i ∈ B, w i ≤ m := by
      by_contra hn
      rw [not_le] at hn
      have hBn : B.Nonempty := nonempty_iff_ne_empty.2 fun h0 => by rw [h0, sum_empty] at hn; linarith
      obtain ⟨j, hj, hmin⟩ := B.exists_min_image q hBn
      obtain ⟨hjP, hjt⟩ := mem_filter.1 hj
      have h1 : q j ∈ V := mem_filter.2 ⟨mem_insert_of_mem (mem_image_of_mem q hjP), hq j hjP, hn.le.trans
        (sum_le_sum_of_subset_of_nonneg (fun i hi => mem_filter.2 ⟨(mem_filter.1 hi).1, hmin i hi⟩) fun i hi _ => hw i (mem_filter.1 hi).1)⟩
      exact absurd (V.le_max' _ h1) (not_le.2 hjt)
    have hsplit : ∑ i ∈ P.filter (fun i => t ≤ q i), w i = ∑ i ∈ B, w i + ∑ i ∈ E, w i := by
      rw [← sum_union (disjoint_left.2 fun i h1 h2 => absurd (mem_filter.1 h2).2 (mem_filter.1 h1).2.ne')]
      refine sum_congr (ext fun i => ?_) fun _ _ => rfl
      simp only [hB, mem_union, mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h2.lt_or_eq with h3 | h3
        · exact Or.inl ⟨h1, h3⟩
        · exact Or.inr ⟨h1, h3.symm⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.le⟩
        · exact ⟨h1, h2.ge⟩
    rw [hsplit] at htm
    have hE0 : 0 ≤ ∑ i ∈ E, w i := sum_nonneg fun i hi => hw i (mem_filter.1 hi).1
    obtain ⟨θ, hθ0, hθ1, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * ∑ i ∈ E, w i = m - ∑ i ∈ B, w i := by
      rcases hE0.eq_or_lt with h0 | h0
      · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul]; linarith⟩
      · exact ⟨(m - ∑ i ∈ B, w i) / ∑ i ∈ E, w i, div_nonneg (by linarith) h0.le, (div_le_one h0).2 (by linarith), div_mul_cancel₀ _ h0.ne'⟩
    have hc : ∀ g : ι → ℝ, ∑ i ∈ P, (if t < q i then w i else if q i = t then θ * w i else 0) * g i =
        ∑ i ∈ B, w i * g i + θ * ∑ i ∈ E, w i * g i := fun g => by
      rw [hB, hE, sum_filter, sum_filter, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases h1 : t < q i
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h1.ne']; ring
      · rw [ite_eq_right h1, ite_eq_right h1]; split_ifs <;> ring
    refine ⟨fun i => if t < q i then w i else if q i = t then θ * w i else 0, fun i hi => ?_, ?_, ?_⟩
    · have := hw i hi
      dsimp only
      split_ifs
      · exact ⟨this, le_rfl⟩
      · exact ⟨mul_nonneg hθ0 this, by nlinarith⟩
      · exact ⟨le_rfl, this⟩
    · have := hc fun _ => 1
      simp only [mul_one] at this
      rw [this, hθ]; ring
    · rw [hc q]
      have h1 : ∑ i ∈ E, w i * q i = t * ∑ i ∈ E, w i := by
        rw [mul_sum]; exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]; ring
      have h2 : ∑ i ∈ B, w i * q i = ∑ i ∈ P, w i * (max (q i) t - t) + t * ∑ i ∈ B, w i := by
        rw [mul_sum, hB, sum_filter, sum_filter, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        by_cases h1 : t < q i
        · rw [ite_eq_left h1, ite_eq_left h1, max_eq_left h1.le]; ring
        · rw [ite_eq_right h1, ite_eq_right h1, max_eq_right (not_lt.1 h1)]; ring
      have h3 : a * m - t * m ≤ ∑ i ∈ P, w i * (max (p i) t - t) := by
        have h4 : a * (a * m - t * m) = ∑ i ∈ P, w i * ((a - t) * p i) := by
          rw [sum_congr rfl fun i _ => show w i * ((a - t) * p i) = (a - t) * (w i * p i) by ring, ← mul_sum, hm]; ring
        refine le_of_mul_le_mul_left ?_ ha
        rw [h4, mul_sum]
        refine sum_le_sum fun i hi => ?_
        have h5 : (a - t) * p i ≤ a * (max (p i) t - t) := by
          rcases hp i hi with h | h
          · rw [h, max_eq_right ht0]; linarith
          · rw [h]; nlinarith [le_max_left a t]
        nlinarith [hw i hi]
      have h6 : ∑ i ∈ P, w i * (max (p i) t - t) ≤ ∑ i ∈ P, w i * (max (q i) t - t) := by
        have := h t
        simp only [mul_sub, sum_sub_distrib]; linarith
      rw [h1, h2]
      nlinarith
  · rintro ⟨c, hc, hcm, hcq⟩ t
    rcases le_or_gt a t with hat | hat
    · refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
      have : p i ≤ t := by rcases hp i hi with h | h <;> rw [h] <;> linarith
      rw [max_eq_right this]; exact le_max_right _ _
    rcases le_or_gt t 0 with ht | ht
    · rw [sum_max_low hp0 ht, hm]
      exact hcq.trans (sum_le_sum fun i hi => mul_le_mul (hc i hi).2 (le_max_left _ _) (hq i hi) (hw i hi))
    · have h1 : ∑ i ∈ P, w i * max (p i) t = ∑ i ∈ P, w i * t + (a - t) * m := by
        refine mul_left_cancel₀ ha.ne' ?_
        rw [mul_add, show a * ((a - t) * m) = (a - t) * (a * m) by ring, ← hm, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        rcases hp i hi with h | h
        · rw [h, max_eq_right ht.le]; ring
        · rw [h, max_eq_left hat.le]; ring
      have h2 : ∑ i ∈ P, w i * t + ∑ i ∈ P, c i * (q i - t) ≤ ∑ i ∈ P, w i * max (q i) t := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun i hi => ?_
        obtain ⟨h3, h4⟩ := hc i hi
        have h5 : c i * (q i - t) ≤ c i * (max (q i) t - t) := mul_le_mul_of_nonneg_left (by linarith [le_max_left (q i) t]) h3
        have h6 : c i * (max (q i) t - t) ≤ w i * (max (q i) t - t) := mul_le_mul_of_nonneg_right h4 (by linarith [le_max_right (q i) t])
        linarith
      have h3 : ∑ i ∈ P, c i * (q i - t) = ∑ i ∈ P, c i * q i - t * m := by
        rw [← hcm, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [h3] at h2
      linarith

theorem three_iff {m₀ m₁ m₂ e e' a' : ℝ} (h0 : 0 < m₀) (h1 : 0 < m₁) (h2 : 0 < m₂) (hea : e ≤ a) (hee : e ≤ e') (hea' : e' ≤ a') :
    FiniteLots.Sup (univ : Finset (Fin 3)) ![m₀, m₁, m₂] ![-a', -e', -e'] ![-a, -a, -e] ↔
      e < a ∧ a' ≤ a ∧ m₀ * a' + (m₁ + m₂) * e' ≤ (m₀ + m₁) * a + m₂ * e := by
  have ex : ∀ (φ : ℝ → ℝ) (x y z : ℝ), ∑ i : Fin 3, (![m₀, m₁, m₂] : Fin 3 → ℝ) i * φ ((![x, y, z] : Fin 3 → ℝ) i) = m₀ * φ x + m₁ * φ y + m₂ * φ z :=
    fun φ x y z => by simp [Fin.sum_univ_three]
  unfold FiniteLots.Sup FiniteLots.Weak
  simp only [ex]
  constructor
  · rintro ⟨hw, φ, hφ, hlt⟩
    have hid := hw id chooser_id
    simp only [id] at hid
    have hcap := hw _ (chooser_min (-a))
    simp only [min_self] at hcap
    rw [min_eq_right (a := -e) (by linarith)] at hcap
    refine ⟨lt_of_le_of_ne hea fun he => ?_, ?_, by linarith⟩
    · subst he
      have k1 := mul_le_mul_of_nonneg_left (hφ.1 (show -a' ≤ -e by linarith)) h0.le
      have k2 := mul_le_mul_of_nonneg_left (hφ.1 (show -e' ≤ -e by linarith)) h1.le
      have k3 := mul_le_mul_of_nonneg_left (hφ.1 (show -e' ≤ -e by linarith)) h2.le
      linarith
    · by_contra hn
      rw [not_le] at hn
      have k1 : m₀ * min (-a') (-a) < m₀ * -a := mul_lt_mul_of_pos_left ((min_le_left _ _).trans_lt (by linarith)) h0
      have k2 := mul_le_mul_of_nonneg_left (min_le_right (-e') (-a)) h1.le
      have k3 := mul_le_mul_of_nonneg_left (min_le_right (-e') (-a)) h2.le
      linarith
  · rintro ⟨hlt, ha', ht⟩
    have hd : 0 < a - e := by linarith
    constructor
    · intro φ hφ
      have chord : ∀ q, e ≤ q → q ≤ a → (a - q) * φ (-e) + (q - e) * φ (-a) ≤ (a - e) * φ (-q) := fun q hq1 hq2 => by
        have hc := hφ.2.2 (Set.mem_univ (-e)) (Set.mem_univ (-a)) (div_nonneg (sub_nonneg.2 hq2) hd.le) (div_nonneg (sub_nonneg.2 hq1) hd.le)
          (by field_simp; ring)
        simp only [smul_eq_mul] at hc
        rw [show (a - q) / (a - e) * -e + (q - e) / (a - e) * -a = -q by field_simp; ring] at hc
        have := mul_le_mul_of_nonneg_left hc hd.le
        have e1 : (a - e) * ((a - q) / (a - e) * φ (-e) + (q - e) / (a - e) * φ (-a)) = (a - q) * φ (-e) + (q - e) * φ (-a) := by field_simp
        linarith
      have k1 := mul_le_mul_of_nonneg_left (chord a' (hee.trans hea') ha') h0.le
      have k2 := mul_le_mul_of_nonneg_left (chord e' hee (hea'.trans ha')) (add_pos h1 h2).le
      have hA : 0 ≤ φ (-e) - φ (-a) := sub_nonneg.2 (hφ.1 (by linarith))
      have k3 := mul_nonneg hA (sub_nonneg.2 ht)
      refine le_of_mul_le_mul_left ?_ hd
      nlinarith
    · rcases ha'.lt_or_eq with h | h
      · refine ⟨_, chooser_min (-((a' + a) / 2)), ?_⟩
        rw [min_eq_left (a := -a) (by linarith), min_eq_right (a := -e) (by linarith), min_eq_right (a := -a') (by linarith), min_eq_right (a := -e') (by linarith)]
        nlinarith
      · subst h
        have he : e' < a' := by
          by_contra hn
          have : e' = a' := le_antisymm hea' (not_lt.1 hn)
          subst this
          nlinarith
        refine ⟨_, chooser_min (-((e' + a') / 2)), ?_⟩
        rw [min_eq_left (a := -a') (by linarith), min_eq_right (a := -e) (by linarith), min_eq_right (a := -e') (by linarith)]
        nlinarith

variable {W : World} {C : Contract W}

noncomputable def pr (C : Contract W) (E : C.State → Prop) [DecidablePred E] : ℝ := ∑ s ∈ C.states, if E s then C.prob s else 0

theorem checked_spares_iff {checked unchecked : C.State → W.Being → ℝ} {G : Finset W.Being} (hG : G.Nonempty) {F J : C.State → Prop} [DecidablePred F]
    [DecidablePred J] (hJF : ∀ s, J s → F s) (hJ : ∃ s, J s) (hF : ∃ s, F s ∧ ¬ J s) (hN : ∃ s, ¬ F s) {e e' a' : ℝ} (hea : e ≤ a) (hee : e ≤ e') (hea' : e' ≤ a')
    (hc : ∀ s, ∀ b ∈ G, checked s b = -if J s then a' else e') (hu : ∀ s, ∀ b ∈ G, unchecked s b = -if F s then a else e)
    (ho : ∀ s b, b ∉ G → checked s b = unchecked s b) :
    C.SuperiorP checked unchecked ↔ e < a ∧ a' ≤ a ∧
      pr C J * a' + pr C (fun s => ¬ J s) * e' ≤ pr C F * a + pr C (fun s => ¬ F s) * e := by
  classical
  let cell : C.State → W.Being → Fin 3 := fun s _ => if J s then 0 else if F s then 1 else 2
  have hlots := FiniteLots.OnLots.of_cells (C := C) (u := checked) (v := unchecked) (x := ![-a', -e', -e']) (y := ![-a, -a, -e]) (G := G) cell
    (fun s b hb => by rw [hc s b hb]; by_cases h1 : J s <;> by_cases h2 : F s <;> simp [cell, h1, h2])
    (fun s b hb => by
      rw [hu s b hb]
      by_cases h1 : J s
      · simp [cell, h1, hJF s h1]
      · by_cases h2 : F s <;> simp [cell, h1, h2]) ho
  set g := ∑ b ∈ G, C.chance b with hg
  have hg0 : 0 < g := sum_pos (fun b _ => C.chance_pos b) hG
  have prpos : ∀ (E : C.State → Prop) [DecidablePred E], (∃ s, E s) → 0 < pr C E := fun E _ ⟨s, hs⟩ =>
    sum_pos' (fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]) ⟨s, C.mem_states s, by rw [ite_eq_left hs]; exact C.prob_pos s⟩
  have hm : ∀ (E : C.State → Prop) [DecidablePred E] (i : Fin 3), (∀ s b, cell s b = i ↔ E s) →
      ∑ q ∈ C.states ×ˢ G, (if cell q.1 q.2 = i then C.prob q.1 * C.chance q.2 else 0) = pr C E * g := fun E _ i hE => by
    unfold pr
    rw [sum_product, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : E s
    · rw [ite_eq_left hs, hg, mul_sum]; exact sum_congr rfl fun b _ => ite_eq_left ((hE s b).2 hs)
    · rw [ite_eq_right hs, zero_mul]; exact sum_eq_zero fun b _ => ite_eq_right fun h => hs ((hE s b).1 h)
  have w0 := hm J 0 fun s _ => by by_cases h1 : J s <;> by_cases h2 : F s <;> simp [cell, h1, h2]
  have w1 := hm (fun s => F s ∧ ¬ J s) 1 fun s _ => by by_cases h1 : J s <;> by_cases h2 : F s <;> simp [cell, h1, h2]
  have w2 := hm (fun s => ¬ F s) 2 fun s _ => by
    by_cases h1 : J s
    · simp [cell, h1, hJF s h1]
    · by_cases h2 : F s <;> simp [cell, h1, h2]
  have hw : (fun i : Fin 3 => ∑ q ∈ C.states ×ˢ G, if cell q.1 q.2 = i then C.prob q.1 * C.chance q.2 else 0) =
      ![pr C J * g, pr C (fun s => F s ∧ ¬ J s) * g, pr C (fun s => ¬ F s) * g] := by
    funext i; fin_cases i
    exacts [w0, w1, w2]
  rw [hw] at hlots
  rw [FiniteLots.superiorP_iff hlots, three_iff (mul_pos (prpos _ hJ) hg0) (mul_pos (prpos _ hF) hg0) (mul_pos (prpos _ hN) hg0) hea hee hea']
  have e1 : pr C F = pr C J + pr C (fun s => F s ∧ ¬ J s) := by
    unfold pr; rw [← sum_add_distrib]
    exact sum_congr rfl fun s _ => by by_cases h1 : J s <;> by_cases h2 : F s <;> simp [h1, h2]; exact absurd (hJF s h1) h2
  have e2 : pr C (fun s => ¬ J s) = pr C (fun s => F s ∧ ¬ J s) + pr C (fun s => ¬ F s) := by
    unfold pr; rw [← sum_add_distrib]
    exact sum_congr rfl fun s _ => by by_cases h1 : J s <;> by_cases h2 : F s <;> simp [h1, h2]; exact absurd (hJF s h1) h2
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [e1, e2]
  constructor <;> intro h
  · refine le_of_mul_le_mul_right ?_ hg0; nlinarith
  · have := mul_le_mul_of_nonneg_right h hg0.le; nlinarith

end Suffering

section Tasks

variable {J : Type*} {P : Finset J} {r δ : J → ℝ} {h : ℝ}

theorem least_pay (hd : ∑ j ∈ P, δ j ≤ 1) (h0 : 0 ≤ h) (hr : ∀ j ∈ P, r j ≤ h * δ j) : ∑ j ∈ P, r j ≤ h := by
  have h1 := sum_le_sum hr
  rw [← mul_sum] at h1
  nlinarith

theorem least_pay_only (hpos : 0 < ∑ j ∈ P, r j) (hd : ∑ j ∈ P, δ j ≤ 1) :
    (∀ j ∈ P, r j ≤ (∑ i ∈ P, r i) * δ j) ↔ ∀ j ∈ P, δ j = r j / ∑ i ∈ P, r i := by
  constructor
  · intro hr j hj
    have h1 : ∑ j ∈ P, ((∑ i ∈ P, r i) * δ j - r j) ≤ 0 := by
      rw [sum_sub_distrib, ← mul_sum]; nlinarith
    have h2 := (sum_eq_zero_iff_of_nonneg fun j hj => sub_nonneg.2 (hr j hj)).1 (le_antisymm h1 (sum_nonneg fun j hj => sub_nonneg.2 (hr j hj))) j hj
    rw [eq_div_iff hpos.ne']; linarith
  · intro he j hj
    rw [he j hj, mul_div_cancel₀ _ hpos.ne']

end Tasks

section Founding

open Revision.Art36APG

noncomputable def relief : Fin 2 → Fin 2 → ℝ := ![![2, 2], ![7 / 2, 1 / 2]]

theorem founding_strict : (∀ s, ∀ φ, Chooser φ → branch original s φ ≤ branch relief s φ) ∧ (∀ s, ∃ φ, Chooser φ ∧ branch original s φ < branch relief s φ) ∧
    (∀ φ, Chooser φ → founding relief φ ≤ founding original φ) ∧ ∃ φ, Chooser φ ∧ founding relief φ < founding original φ := by
  have tr : ∀ {φ : ℝ → ℝ}, Chooser φ → ∀ {x y t : ℝ}, 0 ≤ t → t ≤ 1 → φ x + φ y ≤ φ (t * x + (1 - t) * y) + φ ((1 - t) * x + t * y) := fun hφ x y t h0 h1 => by
    have a1 := hφ.2.2 (Set.mem_univ x) (Set.mem_univ y) h0 (sub_nonneg.2 h1) (by ring)
    have a2 := hφ.2.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.2 h1) h0 (by ring)
    simp only [smul_eq_mul] at a1 a2
    linarith
  refine ⟨fun s φ hφ => ?_, fun s => ?_, fun φ hφ => ?_, fun x => min x 2, chooser_min 2, ?_⟩
  · have h1 := tr hφ (x := 0) (y := 4) (t := 1 / 2) (by norm_num) (by norm_num)
    have h2 := tr hφ (x := 4) (y := 0) (t := 7 / 8) (by norm_num) (by norm_num)
    norm_num at h1 h2
    fin_cases s <;> norm_num [branch, original, relief] <;> linarith
  · fin_cases s
    · exact ⟨_, chooser_min 2, by norm_num [branch, original, relief]⟩
    · exact ⟨_, chooser_min (1 / 2), by norm_num [branch, original, relief, min_def]⟩
  · have h1 := tr hφ (x := 11 / 4) (y := 5 / 4) (t := 1 / 2) (by norm_num) (by norm_num)
    norm_num at h1
    norm_num [founding, mean, original, relief]
    linarith
  · norm_num [founding, mean, original, relief, min_def]

end Founding

section Saving

def Plan (x a d : ℝ) : Prop := 0 < x ∧ 0 < a ∧ 0 < d ∧ d ≤ a - 2 ∧ 2 * x ^ 2 + (a ^ 2 + d ^ 2) / 2 ≤ 19 / 2

def Undistorted (x a d : ℝ) : Prop := 1 / x = (1 / a + 1 / d) / 2

noncomputable def able (x a : ℝ) : ℝ := x + a / 2 - 1

noncomputable def unable (x d : ℝ) : ℝ := x + d / 2

theorem undistorted_le {x a d : ℝ} (h : Plan x a d) (hu : Undistorted x a d) : (able x a + unable x d) / 2 ≤ 2 := by
  obtain ⟨hx, ha, hd, hs, hr⟩ := h
  have e : x * (a + d) = 2 * a * d := by
    unfold Undistorted at hu
    field_simp at hu
    linarith
  obtain ⟨m, hm⟩ : ∃ m, m = (a + d) / 2 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (a - d) / 2 := ⟨_, rfl⟩
  have ha' : a = m + k := by linarith
  have hd' : d = m - k := by linarith
  subst ha' hd'
  have e' : x * m = m ^ 2 - k ^ 2 := by nlinarith
  have hk1 : 1 ≤ k := by linarith
  have hk2 : 1 ≤ k ^ 2 := by nlinarith
  have hr' : 2 * x ^ 2 + 2 * m ^ 2 - x * m ≤ 19 / 2 := by nlinarith
  have hm0 : 0 < m := by linarith
  have hm1 : m < 10 / 3 := by nlinarith [sq_nonneg (x - m / 4)]
  unfold able unable
  by_contra hn
  have hx2 : (5 - m) / 2 < x := by linarith
  have hm2 : 2 < m := by
    have h1 : (5 - m) / 2 * m < x * m := mul_lt_mul_of_pos_right hx2 hm0
    nlinarith
  nlinarith [mul_pos (sub_pos.2 hx2) (show 0 < 2 * x + 5 - 2 * m by linarith), mul_pos (sub_pos.2 hm2) (show 0 < 2 * m - 1 by linarith)]

theorem held_down_better : Plan (42 / 25) (67 / 25) (17 / 25) ∧ able (42 / 25) (67 / 25) = 101 / 50 ∧ unable (42 / 25) (17 / 25) = 101 / 50 ∧
    ∀ x a d, Plan x a d → Undistorted x a d → (∀ φ, Chooser φ → (φ (able x a) + φ (unable x d)) / 2 ≤ φ (101 / 50)) ∧
      (able x a + unable x d) / 2 < 101 / 50 := by
  refine ⟨by unfold Plan; norm_num, by unfold able; norm_num, by unfold unable; norm_num, fun x a d hp hu => ?_⟩
  have h := undistorted_le hp hu
  refine ⟨fun φ hφ => ?_, by linarith⟩
  have h1 := hφ.2.2 (Set.mem_univ (able x a)) (Set.mem_univ (unable x d)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h1
  have h2 := hφ.1 (show 1 / 2 * able x a + 1 / 2 * unable x d ≤ 101 / 50 by linarith)
  linarith

theorem undistorted_two : Plan (3 / 2) 3 1 ∧ Undistorted (3 / 2) 3 1 ∧ able (3 / 2) 3 = 2 ∧ unable (3 / 2) 1 = 2 := by
  unfold Plan Undistorted able unable; norm_num

end Saving

theorem cash_at_price {a q m : ℝ} (hm : 0 < m) (hq : m ≤ q) (ha : q ≤ a) :
    (a ^ 2 / 2 ≤ (a - q) ^ 2 / 2 + m * a ↔ 2 * (q - m) * a ≤ q ^ 2) ∧ -(m * a) ≤ (q - m) * (a - q) - m * a ∧
      ((a - q) ^ 2 / 2 + (q - m) * (a - q) < a ^ 2 / 2 - m * a ↔ 2 * m < q) := by
  refine ⟨by constructor <;> intro h <;> nlinarith, by nlinarith [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 ha)], ?_⟩
  have e : a ^ 2 / 2 - m * a - ((a - q) ^ 2 / 2 + (q - m) * (a - q)) = q * (q - 2 * m) / 2 := by ring
  constructor
  · intro h
    by_contra hn
    nlinarith [mul_nonneg (show 0 ≤ q by linarith) (sub_nonneg.2 (not_lt.1 hn))]
  · intro h
    nlinarith [mul_pos (show 0 < q by linarith) (sub_pos.2 h)]

namespace Example

theorem peaked (c : ℝ) : Peaked Set.univ (fun t => -(t - c) ^ 2) c := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩, Set.mem_univ _, fun t _ ht => ?_⟩
  · simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  · have := pow_pos (abs_pos.2 (sub_ne_zero.2 ht)) 2
    rw [sq_abs] at this
    simp only [sub_self]; norm_num; linarith

theorem from_one_to_three (d : ℝ) :
    (∀ t ∈ (Set.univ : Set ℝ), ¬ ((∀ i : Bool, -(d - bif i then 3 else 1) ^ 2 ≤ -(t - bif i then 3 else 1) ^ 2) ∧
      ∃ i : Bool, -(d - bif i then 3 else 1) ^ 2 < -(t - bif i then 3 else 1) ^ 2)) ↔ 1 ≤ d ∧ d ≤ 3 := by
  rw [band_iff (F := fun (i : Bool) t => -(t - bif i then 3 else 1) ^ 2) (M := fun i : Bool => bif i then 3 else 1) (fun i => peaked _) (Set.mem_univ d)]
  simp only [Bool.exists_bool, Bool.cond_false, Bool.cond_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rcases h1 with h | h <;> linarith, by rcases h2 with h | h <;> linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl h1, Or.inr h2⟩

theorem numbers_suffering :
    FiniteLots.Weak (univ : Finset (Fin 3)) (fun _ => 1) (fun i => -(![4, 3, 0] : Fin 3 → ℝ) i) (fun i => -(![4, 4, 0] : Fin 3 → ℝ) i) ∧
      ¬ FiniteLots.Weak (univ : Finset (Fin 3)) (fun _ => 1) (fun i => -(![5, 1, 1] : Fin 3 → ℝ) i) (fun i => -(![4, 4, 0] : Fin 3 → ℝ) i) ∧
      ¬ FiniteLots.Weak (univ : Finset (Fin 3)) (fun _ => 1) (fun i => -(![4, 4, 0] : Fin 3 → ℝ) i) (fun i => -(![5, 1, 1] : Fin 3 → ℝ) i) := by
  have hp : ∀ i ∈ (univ : Finset (Fin 3)), (![4, 4, 0] : Fin 3 → ℝ) i = 0 ∨ (![4, 4, 0] : Fin 3 → ℝ) i = 4 := fun i _ => by fin_cases i <;> simp
  refine ⟨(spares_iff (a := 4) (by norm_num) (fun _ _ => zero_le_one) hp fun i _ => by fin_cases i <;> simp).2 ⟨fun i _ _ => by fin_cases i <;> simp <;> norm_num, ?_⟩,
    fun h => ?_, fun h => ?_⟩
  · simp [Fin.sum_univ_three]; norm_num
  · have := ((spares_iff (a := 4) (by norm_num) (fun _ _ => zero_le_one) hp fun i _ => by fin_cases i <;> simp).1 h).1 0 (mem_univ _) one_pos
    norm_num at this
  · have := h.mean
    simp [Fin.sum_univ_three] at this
    norm_num at this

theorem numbers_check : (SmallTable.mk (Law := Bool) fun _ _ _ => (0 : ℝ)).SuperiorP (fun (s : Fin 3) (_ : Fin 5) => -if s = 0 then (4 : ℝ) else 1)
    (fun (s : Fin 3) (_ : Fin 5) => -if s ≠ 2 then (4 : ℝ) else 0) := by
  refine (checked_spares_iff (C := SmallTable.mk (Law := Bool) fun _ _ _ => (0 : ℝ)) (G := (univ : Finset (Fin 5))) ⟨0, mem_univ _⟩
    (F := fun s : Fin 3 => s ≠ 2) (J := fun s : Fin 3 => s = 0) (fun s h => by rw [h]; decide) ⟨(0 : Fin 3), rfl⟩ ⟨(1 : Fin 3), by decide⟩
    ⟨(2 : Fin 3), by decide⟩ (a := 4) (e := 0) (e' := 1) (a' := 4) (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    fun _ b hb => absurd (mem_univ (α := Fin 5) b) hb).2 ⟨by norm_num, le_rfl, ?_⟩
  show (∑ s : Fin 3, if s = 0 then (1 : ℝ) else 0) * 4 + (∑ s : Fin 3, if ¬ s = 0 then (1 : ℝ) else 0) * 1 ≤
    (∑ s : Fin 3, if s ≠ 2 then (1 : ℝ) else 0) * 4 + (∑ s : Fin 3, if ¬ s ≠ 2 then (1 : ℝ) else 0) * 0
  simp [Fin.sum_univ_three]
  norm_num

theorem numbers_tasks : ∀ j ∈ (univ : Finset (Fin 3)), (![1, 2, 1] : Fin 3 → ℝ) j ≤ (∑ i : Fin 3, (![1, 2, 1] : Fin 3 → ℝ) i) * (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) j := by
  refine (least_pay_only (P := univ) (by simp [Fin.sum_univ_three]; norm_num) (by simp [Fin.sum_univ_three]; norm_num)).2 fun j _ => ?_
  fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num

end Example

end Lex.BareExactLines
