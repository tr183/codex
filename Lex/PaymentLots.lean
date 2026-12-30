import Lex.Reversals
import Lex.FiniteLots

namespace Lex.PaymentLots

open Filter

variable {a C p K z : ℝ} {q : ℝ × ℝ}

noncomputable def val (a C p K z : ℝ) (φ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ := φ (a - C * q.1) + (q.1 * φ (p + K) + q.2 * φ z + (1 - q.1 - q.2) * φ p)

def Lots : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

def Beats (a C p K z : ℝ) (r q : ℝ × ℝ) : Prop := (∀ φ, Chooser φ → val a C p K z φ q ≤ val a C p K z φ r) ∧ ∃ φ, Chooser φ ∧ val a C p K z φ q < val a C p K z φ r

def Left (a C p K z : ℝ) : Set (ℝ × ℝ) := {q | q ∈ Lots ∧ ∀ r ∈ Lots, ¬ Beats a C p K z r q}

theorem not_beats_self : ¬ Beats a C p K z q q := fun ⟨_, _, _, h⟩ => lt_irrefl _ h

theorem liberty_beaten (hz : z < p) (h : 0 < q.2) : Beats a C p K z (q.1, 0) q := by
  constructor
  · intro φ hφ
    have := mul_le_mul_of_nonneg_left (hφ.1 hz.le) h.le
    unfold val; simp only; linarith
  · refine ⟨id, chooser_id, ?_⟩
    have := mul_lt_mul_of_pos_left hz h
    unfold val; simp only [id]; linarith

theorem step_down {φ : ℝ → ℝ} (hφ : Chooser φ) {x y e : ℝ} (hxy : x ≤ y) (he : 0 ≤ e) : φ (y + e) - φ y ≤ φ (x + e) - φ x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases he.eq_or_lt with rfl | he
  · simp
  have hD : 0 < y - x + e := by linarith
  have h1 := hφ.2.2 (Set.mem_univ x) (Set.mem_univ (y + e)) (div_nonneg (by linarith : 0 ≤ y - x) hD.le) (div_nonneg he.le hD.le) (by field_simp)
  have h2 := hφ.2.2 (Set.mem_univ x) (Set.mem_univ (y + e)) (div_nonneg he.le hD.le) (div_nonneg (by linarith : 0 ≤ y - x) hD.le) (by field_simp; ring)
  simp only [smul_eq_mul] at h1 h2
  rw [show (y - x) / (y - x + e) * x + e / (y - x + e) * (y + e) = x + e by field_simp; ring] at h1
  rw [show e / (y - x + e) * x + (y - x) / (y - x + e) * (y + e) = y by field_simp; ring] at h2
  have h3 : (y - x) / (y - x + e) + e / (y - x + e) = 1 := by field_simp
  have : (y - x) / (y - x + e) * φ x + e / (y - x + e) * φ (y + e) + (e / (y - x + e) * φ x + (y - x) / (y - x + e) * φ (y + e)) = φ x + φ (y + e) := by
    linear_combination (φ x + φ (y + e)) * h3
  linarith

theorem part_le {φ : ℝ → ℝ} (hφ : Chooser φ) (hKC : K ≤ C) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : δ * (φ (p + K) - φ p) ≤ φ (p + C * δ) - φ p := by
  have h2 := hφ.2.2 (Set.mem_univ (p + K)) (Set.mem_univ p) h0 (by linarith : 0 ≤ 1 - δ) (by ring)
  simp only [smul_eq_mul] at h2
  have h3 : φ (δ * (p + K) + (1 - δ) * p) ≤ φ (p + C * δ) := hφ.1 (by nlinarith)
  linarith

theorem low_creator_beaten (hK : 0 < K) (hKC : K ≤ C) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (h : a - C * t ≤ p) : Beats a C p K z (t / 2, 0) (t, 0) := by
  have hC : 0 < C := by linarith
  constructor
  · intro φ hφ
    have h1 := step_down hφ h (by positivity : 0 ≤ C * (t / 2))
    have h2 := part_le (p := p) hφ hKC (by linarith : 0 ≤ t / 2) (by linarith)
    rw [show a - C * t + C * (t / 2) = a - C * (t / 2) by ring] at h1
    unfold val; simp only; linarith
  · refine ⟨fun y => min y (p + C * (t / 2)), chooser_min _, ?_⟩
    have hCt : 0 < C * (t / 2) := by positivity
    unfold val
    simp only
    rw [min_eq_left (by linarith : p ≤ p + C * (t / 2)), min_eq_left (by linarith : a - C * t ≤ p + C * (t / 2)), min_eq_left (by linarith : a - C * (t / 2) ≤ p + C * (t / 2))]
    have h3 : min (p + K) (p + C * (t / 2)) < p + C := (min_le_right _ _).trans_lt (by nlinarith)
    nlinarith

theorem payment_beaten_iff (hz : z < p) (hK : 0 < K) (hKC : K ≤ C) (haC : a - C ≤ p) : (∃ r ∈ Lots, Beats a C p K z r (0, 0)) ↔ C = K ∧ p = a - C := by
  constructor
  · rintro ⟨r, hr, h, φ, hφ, hs⟩
    have h1 := h id chooser_id
    unfold val at h1; simp only [id] at h1
    have hl : r.2 = 0 := by
      by_contra hn
      have := lt_of_le_of_ne hr.2.1 (Ne.symm hn)
      nlinarith [mul_pos this (sub_pos.2 hz), mul_nonneg hr.1 (sub_nonneg.2 hKC)]
    rw [hl] at h1
    have hd : 0 < r.1 := by
      refine lt_of_le_of_ne hr.1 fun hn => ?_
      have : r = (0, 0) := Prod.ext hn.symm hl
      rw [this] at hs; exact lt_irrefl _ hs
    have hCK : C = K := by
      by_contra hn
      have : 0 < C - K := sub_pos.2 (lt_of_le_of_ne hKC (Ne.symm hn))
      nlinarith [mul_pos hd this]
    refine ⟨hCK, ?_⟩
    by_contra hn
    have hlt : a - C < p := lt_of_le_of_ne haC (Ne.symm hn)
    have h2 := h _ (chooser_min (max a p))
    unfold val at h2; simp only [hl] at h2
    have hu : max a p < p + K := max_lt (by linarith) (by linarith)
    rw [min_eq_right hu.le, min_eq_left (le_max_right a p), min_eq_left (show a - C * 0 ≤ max a p by simp), min_eq_left (show a - C * r.1 ≤ max a p from le_max_of_le_left (by nlinarith))] at h2
    nlinarith [mul_pos hd (sub_pos.2 hu)]
  · rintro ⟨h1, h2⟩
    have hC : 0 < C := by linarith
    refine ⟨(1 / 2, 0), by norm_num [Lots], ?_, fun y => min y (p + C / 2), chooser_min _, ?_⟩
    · intro φ hφ
      have := hφ.2.2 (Set.mem_univ (p + K)) (Set.mem_univ p) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      rw [show (1 / 2 : ℝ) * (p + K) + 1 / 2 * p = a - C * (1 / 2) by linarith] at this
      unfold val; simp only
      rw [show a - C * 0 = p + K by linarith]
      linarith
    · unfold val; simp only
      rw [min_eq_left (by linarith : p ≤ p + C / 2), min_eq_right (by linarith : p + C / 2 ≤ a - C * 0), min_eq_right (by linarith : p + C / 2 ≤ p + K), min_eq_left (by linarith : a - C * (1 / 2) ≤ p + C / 2)]
      linarith

theorem high_creator_unbeaten (hz : z < p) (hKC : K ≤ C) (haC : a - C ≤ p) (hK : 0 < K) {t : ℝ} (ht : 0 < t) (h : p < a - C * t) {r : ℝ × ℝ} (hr : r ∈ Lots) : ¬ Beats a C p K z r (t, 0) := by
  rintro ⟨h1, φ, hφ, hs⟩
  have hC : 0 < C := by linarith
  have h2 := h1 _ (chooser_min (a - C * t))
  unfold val at h2; simp only at h2
  rw [min_self, min_eq_left h.le, min_eq_left (hz.trans h).le] at h2
  set m := min (p + K) (a - C * t) with hm
  have hm0 : p < m := lt_min (by linarith) h
  have hmK : m - p ≤ K := by linarith [min_le_left (p + K) (a - C * t)]
  have h3 := min_le_right (a - C * r.1) (a - C * t)
  have h4 := min_le_left (a - C * r.1) (a - C * t)
  have h5 := mul_nonneg hr.2.1 (sub_nonneg.2 hz.le)
  have hd1 : t ≤ r.1 := by
    by_contra hn
    nlinarith [mul_pos (sub_pos.2 (not_le.1 hn)) (sub_pos.2 hm0)]
  have hd : r.1 = t := by
    by_contra hn
    have hlt : 0 < r.1 - t := sub_pos.2 (lt_of_le_of_ne hd1 (Ne.symm hn))
    have h6 : C ≤ m - p := by
      by_contra hc
      nlinarith [mul_pos hlt (sub_pos.2 (not_le.1 hc))]
    have h7 : p + K ≤ a - C * t := by linarith [min_le_right (p + K) (a - C * t)]
    nlinarith [mul_pos hC ht]
  rw [hd] at h2 h3 h4
  rw [min_self] at h2
  have hl : r.2 = 0 := by
    by_contra hn
    have := lt_of_le_of_ne hr.2.1 (Ne.symm hn)
    nlinarith [mul_pos this (sub_pos.2 hz)]
  rw [show r = (t, 0) from Prod.ext hd hl] at hs
  exact lt_irrefl _ hs

theorem left_iff (hz : z < p) (hK : 0 < K) (hKC : K ≤ C) (haC : a - C ≤ p) :
    q ∈ Left a C p K z ↔ q.2 = 0 ∧ (0 < q.1 ∧ p < a - C * q.1 ∨ q.1 = 0 ∧ ¬ (C = K ∧ p = a - C)) := by
  constructor
  · rintro ⟨hq, h⟩
    have hl : q.2 = 0 := by
      by_contra hn
      exact h (q.1, 0) ⟨hq.1, le_rfl, by linarith [hq.2.1, hq.2.2]⟩ (liberty_beaten hz (lt_of_le_of_ne hq.2.1 (Ne.symm hn)))
    refine ⟨hl, ?_⟩
    rcases hq.1.eq_or_lt with h0 | h0
    · refine Or.inr ⟨h0.symm, fun hc => ?_⟩
      obtain ⟨r, hr, hb⟩ := (payment_beaten_iff hz hK hKC haC).2 hc
      exact h r hr (by rwa [show q = (0, 0) from Prod.ext h0.symm hl])
    · refine Or.inl ⟨h0, ?_⟩
      by_contra hc
      have h1 : q.1 ≤ 1 := by linarith [hq.2.2]
      exact h (q.1 / 2, 0) ⟨by linarith, le_rfl, by simp only; linarith⟩ (by have := low_creator_beaten (z := z) hK hKC h0 h1 (not_lt.1 hc); rwa [show q = (q.1, 0) from Prod.ext rfl hl])
  · rintro ⟨hl, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
    · have h2 : q.1 < 1 := by
        by_contra hc
        nlinarith [not_lt.1 hc]
      refine ⟨⟨h0.le, hl.ge, by linarith⟩, fun r hr => ?_⟩
      rw [show q = (q.1, 0) from Prod.ext rfl hl]
      exact high_creator_unbeaten hz hKC haC hK h0 h1 hr
    · have e : q = (0, 0) := Prod.ext h0 hl
      rw [e]
      exact ⟨by norm_num [Lots], fun r hr hb => h1 ((payment_beaten_iff hz hK hKC haC).1 ⟨r, hr, hb⟩)⟩

theorem duty_not_left (hz : z < p) (hK : 0 < K) (hKC : K ≤ C) (haC : a - C ≤ p) : ((1 : ℝ), (0 : ℝ)) ∉ Left a C p K z := fun h => by
  rcases ((left_iff hz hK hKC haC).1 h).2 with ⟨_, h1⟩ | ⟨h0, _⟩
  · simp only [mul_one] at h1; linarith
  · norm_num at h0

def Floor (a C p K z k : ℝ) (q : ℝ × ℝ) : Prop := (0 < q.1 → k ≤ a - C ∧ k ≤ p + K) ∧ (0 < q.2 → k ≤ a ∧ k ≤ z) ∧ (q.1 + q.2 < 1 → k ≤ a ∧ k ≤ p)

theorem floor_iff (hz : z < p) (hK : 0 < K) (hKC : K ≤ C) (h : a - C < p) (hq : q ∈ Left a C p K z) : Floor a C p K z (min a p) q ↔ q = (0, 0) := by
  have h1 := (left_iff hz hK hKC h.le).1 hq
  constructor
  · intro hf
    refine Prod.ext ?_ h1.1
    by_contra hn
    have := (hf.1 (lt_of_le_of_ne hq.1.1 (Ne.symm hn))).1
    exact absurd this (not_le.2 (lt_min (by linarith) h))
  · rintro rfl
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _), fun _ => ⟨min_le_left _ _, min_le_right _ _⟩⟩

theorem payment_left (hz : z < p) (hK : 0 < K) (hKC : K ≤ C) (h : a - C < p) : ((0 : ℝ), (0 : ℝ)) ∈ Left a C p K z :=
  (left_iff hz hK hKC h.le).2 ⟨rfl, Or.inr ⟨rfl, fun hc => h.ne' hc.2⟩⟩

theorem payment_kept (hz : z < p) (hK : 0 < K) (hKC : K ≤ C) (h : a - C < p) {Ps : List (ℝ × ℝ → Prop)} (hF : Floor a C p K z (min a p) ∈ Ps) : ((0 : ℝ), (0 : ℝ)) ∈ Reversals.undom Ps (Left a C p K z) :=
  Reversals.mem_undom_of_sole_pass hF (payment_left hz hK hKC h) ((floor_iff hz hK hKC h (payment_left hz hK hKC h)).2 rfl) fun _ hx => (floor_iff hz hK hKC h hx).1

theorem payment_alone (hz : z < p) (hK : 0 < K) (hKC : K ≤ C) (h : a - C < p) {Ps : List (ℝ × ℝ → Prop)} (hF : Floor a C p K z (min a p) ∈ Ps) :
    Reversals.undom Ps (Left a C p K z) = {(0, 0)} ↔ ∀ x ∈ Left a C p K z, ∀ Q ∈ Ps, Q x → Q (0, 0) :=
  Reversals.undom_eq_singleton_iff hF (payment_left hz hK hKC h) ((floor_iff hz hK hKC h (payment_left hz hK hKC h)).2 rfl) fun _ hx => (floor_iff hz hK hKC h hx).1

theorem all_kept (hz : z < p) (hK : 0 < K) (hKC : K ≤ C) (h : p = a - C) {Ps : List (ℝ × ℝ → Prop)} (hP : ∀ Q ∈ Ps, Q = Floor a C p K z p ∨ ∀ x ∈ Left a C p K z, ∀ y ∈ Left a C p K z, Q x → Q y) :
    Reversals.undom Ps (Left a C p K z) = Left a C p K z := by
  have hfl : ∀ x ∈ Left a C p K z, Floor a C p K z p x := fun x hx => by
    have h1 := (left_iff hz hK hKC h.ge).1 hx
    exact ⟨fun _ => ⟨h.le, by linarith⟩, fun h2 => absurd h1.1 h2.ne', fun _ => ⟨by linarith, le_rfl⟩⟩
  refine Set.Subset.antisymm (Reversals.undom_subset _ _) fun x hx => ⟨hx, fun y hy hd => ?_⟩
  obtain ⟨_, Q, hQ, h1, h2⟩ := hd
  rcases hP Q hQ with rfl | hc
  · exact h2 (hfl x hx)
  · exact h2 (hc y hy x hx h1)

theorem expost {φ : ℝ → ℝ} (hq : q ∈ Lots) (h1 : φ (a - C) + φ (p + K) ≤ φ a + φ p) (h2 : φ a + φ z ≤ φ a + φ p) :
    q.1 * (φ (a - C) + φ (p + K)) + q.2 * (φ a + φ z) + (1 - q.1 - q.2) * (φ a + φ p) ≤ φ a + φ p := by
  nlinarith [mul_le_mul_of_nonneg_left h1 hq.1, mul_le_mul_of_nonneg_left h2 hq.2.1]

theorem example_tie : Left 4 2 2 2 1 = {q | q.2 = 0 ∧ 0 < q.1 ∧ q.1 < 1} := by
  ext q
  rw [left_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  constructor
  · rintro ⟨h, ⟨h1, h2⟩ | ⟨_, h2⟩⟩
    · exact ⟨h, h1, by linarith⟩
    · norm_num at h2
  · rintro ⟨h, h1, h2⟩; exact ⟨h, Or.inl ⟨h1, by linarith⟩⟩

theorem example_strict : Left 4 2 3 1 1 = {q | q.2 = 0 ∧ 0 ≤ q.1 ∧ q.1 < 1 / 2} := by
  ext q
  rw [left_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  constructor
  · rintro ⟨h, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
    · exact ⟨h, h1.le, by linarith⟩
    · exact ⟨h, h1.ge, by rw [h1]; norm_num⟩
  · rintro ⟨h, h1, h2⟩
    rcases h1.eq_or_lt with e | e
    · exact ⟨h, Or.inr ⟨e.symm, by norm_num⟩⟩
    · exact ⟨h, Or.inl ⟨e, by linarith⟩⟩

end Lex.PaymentLots
