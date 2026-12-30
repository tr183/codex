import Lex.UnequalPayers

namespace Lex.LotsOfProof

open Finset Contract UnequalPayers

variable {a b c s t t' : ℝ}

def val (a b c s : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ := a * ((1 - t) * φ (-c) + t * φ 0) + b * φ (-(s * t))

def Prefers (a b c s t' t : ℝ) : Prop := ∀ φ, Chooser φ → val a b c s φ t ≤ val a b c s φ t'

def Left (a b c s t : ℝ) : Prop := ∀ t', 0 ≤ t' → t' ≤ 1 → ¬ (Prefers a b c s t' t ∧ ∃ φ, Chooser φ ∧ val a b c s φ t < val a b c s φ t')

theorem raise_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hs : 0 < s) (ht : 0 ≤ t) (htt : t < t') : Prefers a b c s t' t ↔ s * t' ≤ c ∧ b * s ≤ a * (c - s * t) := by
  have hd : 0 < t' - t := sub_pos.2 htt
  have h := one_protected_iff (J := (univ : Finset Unit)) (v := fun _ => b) (y := fun _ => -(s * t)) (c := fun _ => s * (t' - t)) (a := -c) (G := c) (mul_pos ha hd) hc (fun _ _ => hb) fun _ _ => mul_pos hs hd
  have e : -(s * t) - s * (t' - t) = -(s * t') := by ring
  simp only [univ_unique, sum_singleton, mem_singleton, lostTo, e, neg_add_cancel, min_self, sub_neg_eq_add] at h
  rw [min_eq_left (by nlinarith : -(s * t') ≤ -(s * t)), min_eq_right (by linarith [mul_nonneg hs.le ht] : -(s * t) + c ≤ c)] at h
  have lhs : Prefers a b c s t' t ↔ ∀ φ, Chooser φ → b * (φ (-(s * t)) - φ (-(s * t'))) ≤ a * (t' - t) * (φ 0 - φ (-c)) := by
    refine forall₂_congr fun φ _ => ?_
    unfold val
    constructor <;> intro H <;> linarith
  rw [lhs, h]
  refine and_congr ⟨fun H => neg_le_neg_iff.1 (H () trivial), fun H _ _ => neg_le_neg H⟩ ?_
  have e1 : b * (-(s * t) - -(s * t')) = b * s * (t' - t) := by ring
  have e2 : a * (t' - t) * (-(s * t) + c) = a * (c - s * t) * (t' - t) := by ring
  rw [e1, e2, mul_le_mul_iff_left₀ hd]
  exact ⟨fun H => H () trivial, fun H _ _ => H⟩

theorem lower_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) (ht' : 0 ≤ t') (htt : t' < t) : Prefers a b c s t' t ↔ c ≤ s * t ∧ a * c ≤ b * s := by
  have hd : 0 < t - t' := sub_pos.2 htt
  have h := one_protected_iff (J := (univ : Finset Unit)) (v := fun _ => a * (t - t')) (y := fun _ => (0 : ℝ)) (c := fun _ => c) (a := -(s * t)) (G := s * (t - t')) hb (mul_pos hs hd).le (fun _ _ => mul_pos ha hd) fun _ _ => hc
  have e : -(s * t) + s * (t - t') = -(s * t') := by ring
  simp only [univ_unique, sum_singleton, mem_singleton, lostTo, e, min_self, zero_sub, sub_neg_eq_add, zero_add] at h
  rw [min_eq_left (by linarith : -c ≤ 0), min_eq_left (by nlinarith [mul_nonneg hs.le ht'] : s * (t - t') ≤ s * t)] at h
  have lhs : Prefers a b c s t' t ↔ ∀ φ, Chooser φ → a * (t - t') * (φ 0 - φ (-c)) ≤ b * (φ (-(s * t')) - φ (-(s * t))) := by
    refine forall₂_congr fun φ _ => ?_
    unfold val
    constructor <;> intro H <;> linarith
  rw [lhs, h]
  refine and_congr ⟨fun H => neg_le_neg_iff.1 (H () trivial), fun H _ _ => neg_le_neg H⟩ ?_
  have e1 : a * (t - t') * -(-c) = a * c * (t - t') := by ring
  have e2 : b * (s * (t - t')) = b * s * (t - t') := by ring
  rw [e1, e2, mul_le_mul_iff_left₀ hd]
  exact ⟨fun H => H () trivial, fun H _ _ => H⟩

theorem left_iff (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hs : 0 < s) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Left a b c s t ↔ (t = 0 ∨ t * s < c) ∧ (t = 1 ∨ c < t * s + b / a * s) := by
  have hb : 0 < b := ha.trans_le hab
  have cond : c < t * s + b / a * s ↔ a * (c - s * t) < b * s := by
    have : b / a * s = b * s / a := by ring
    rw [this, ← sub_lt_iff_lt_add', lt_div_iff₀ ha]
    constructor <;> intro h <;> linarith
  rw [cond]
  constructor
  · intro H
    constructor
    · by_contra hn
      push Not at hn
      have ht : 0 < t := lt_of_le_of_ne h0 (Ne.symm hn.1)
      have hcs : c ≤ s * t := by linarith [hn.2]
      have hsc : c ≤ s := hcs.trans (by nlinarith)
      refine H (t / 2) (by linarith) (by linarith) ⟨(lower_iff ha hb hc hs (by linarith) (by linarith)).2 ⟨hcs, mul_le_mul hab hsc hc.le hb.le⟩, _, chooser_min (-(s * (t / 2))), ?_⟩
      have hst : 0 < s * t := mul_pos hs ht
      simp only [val]
      rw [min_eq_right (by linarith : -(s * (t / 2)) ≤ 0), min_self, min_eq_left (by linarith : -(s * t) ≤ -(s * (t / 2)))]
      have hlow : -(s * t) ≤ min (-c) (-(s * (t / 2))) := le_min (by linarith) (by linarith)
      set m := min (-c) (-(s * (t / 2)))
      have k1 : a * (t / 2) * (-(s * (t / 2)) - m) ≤ a * (t / 2) * (s * (t / 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have k2 : a * (t / 2) * (s * (t / 2)) < b * (s * (t / 2)) := mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
      have e : a * ((1 - t / 2) * m + t / 2 * -(s * (t / 2))) + b * -(s * (t / 2)) - (a * ((1 - t) * m + t * -(s * (t / 2))) + b * -(s * t)) =
        b * (s * (t / 2)) - a * (t / 2) * (-(s * (t / 2)) - m) := by ring
      linarith
    · by_contra hn
      push Not at hn
      have ht : t < 1 := lt_of_le_of_ne h1 hn.1
      have hsc : s ≤ c - s * t := by
        refine le_of_mul_le_mul_left ?_ ha
        exact (mul_le_mul_of_nonneg_right hab hs.le).trans hn.2
      have hst : 0 ≤ s * t := mul_nonneg hs.le h0
      have hlt : s * ((t + 1) / 2) < c := by nlinarith
      refine H ((t + 1) / 2) (by linarith) (by linarith) ⟨(raise_iff ha hb hc.le hs h0 (by linarith)).2 ⟨hlt.le, hn.2⟩, _, chooser_min (-(s * ((t + 1) / 2))), ?_⟩
      simp only [val]
      rw [min_eq_left (by linarith : -c ≤ -(s * ((t + 1) / 2))), min_self, min_eq_right (by nlinarith : -(s * ((t + 1) / 2)) ≤ 0), min_eq_right (by nlinarith : -(s * ((t + 1) / 2)) ≤ -(s * t))]
      nlinarith [mul_pos (mul_pos ha (sub_pos.2 ht)) (sub_pos.2 hlt)]
  · rintro ⟨h2, h3⟩ t' h0' h1' ⟨hp, φ, hφ, hlt⟩
    rcases lt_trichotomy t t' with h | h | h
    · have := (raise_iff ha hb hc.le hs h0 h).1 hp
      rcases h3 with h3 | h3
      · linarith
      · exact absurd this.2 (not_le.2 h3)
    · rw [h] at hlt; exact lt_irrefl _ hlt
    · have := (lower_iff ha hb hc hs h0' h).1 hp
      rcases h2 with h2 | h2
      · linarith
      · linarith [this.1]

theorem fair_iff (ha : 0 < a) (hc : 0 < c) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Left a a c c t ↔ 0 < t ∧ t < 1 := by
  rw [left_iff ha le_rfl hc hc h0 h1, div_self ha.ne', one_mul]
  constructor
  · rintro ⟨h2, h3⟩
    constructor
    · refine lt_of_le_of_ne h0 fun h => ?_
      rcases h3 with h3 | h3
      · linarith
      · rw [← h] at h3; linarith
    · refine lt_of_le_of_ne h1 fun h => ?_
      rcases h2 with h2 | h2
      · linarith
      · rw [h] at h2; linarith
  · rintro ⟨h2, h3⟩
    exact ⟨Or.inr (by nlinarith), Or.inr (by nlinarith [mul_pos h2 hc])⟩

theorem averaged_iff (ha : 0 < a) (hb : 0 < b) (one : a + b = 1) (hc : 0 < c) (hs : 0 < s) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Left a 1 c (b * s) t ↔ (t = 0 ∨ t * (b * s) < c) ∧ (t = 1 ∨ c < t * (b * s) + b * s / a) := by
  rw [left_iff ha (by linarith) hc (mul_pos hb hs) h0 h1, div_mul_eq_mul_div, one_mul]

theorem averaged_fair_iff (hc : 0 < c) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Left (1 / 2) 1 c (1 / 2 * c) t ↔ 0 < t := by
  rw [averaged_iff one_half_pos one_half_pos (by norm_num) hc hc h0 h1]
  constructor
  · rintro ⟨-, h | h⟩
    · rw [h]; exact one_pos
    · have : 0 < t * (1 / 2 * c) := by linarith [show 1 / 2 * c / (1 / 2) = c by ring]
      exact pos_of_mul_pos_left this (by linarith)
  · intro h
    have k : 0 < t * (1 / 2 * c) := mul_pos h (by linarith)
    exact ⟨Or.inr (by nlinarith [mul_nonneg (sub_nonneg.2 h1) hc.le]), Or.inr (by linarith [show 1 / 2 * c / (1 / 2) = c by ring])⟩

def valBoth (a b c s : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ := a * ((1 - t) * φ (-c) + t * φ 0) + b * (t * φ (-s) + (1 - t) * φ 0)

theorem both_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) (htt : t' < t) : (∀ φ, Chooser φ → valBoth a b c s φ t ≤ valBoth a b c s φ t') ↔ c ≤ s ∧ a * c ≤ b * s := by
  have hd : 0 < t - t' := sub_pos.2 htt
  have h := one_protected_iff (J := (univ : Finset Unit)) (v := fun _ => a) (y := fun _ => (0 : ℝ)) (c := fun _ => c) (a := -s) (G := s) hb hs.le (fun _ _ => ha) fun _ _ => hc
  simp only [univ_unique, sum_singleton, mem_singleton, lostTo, neg_add_cancel, min_self, zero_sub, sub_neg_eq_add, zero_add] at h
  rw [min_eq_left (by linarith : -c ≤ 0), neg_neg] at h
  have lhs : (∀ φ, Chooser φ → valBoth a b c s φ t ≤ valBoth a b c s φ t') ↔ ∀ φ, Chooser φ → a * (φ 0 - φ (-c)) ≤ b * (φ 0 - φ (-s)) := by
    refine forall₂_congr fun φ _ => ?_
    have e : valBoth a b c s φ t' - valBoth a b c s φ t = (t - t') * (b * (φ 0 - φ (-s)) - a * (φ 0 - φ (-c))) := by unfold valBoth; ring
    constructor
    · intro H
      have : 0 ≤ (t - t') * (b * (φ 0 - φ (-s)) - a * (φ 0 - φ (-c))) := e ▸ sub_nonneg.2 H
      linarith [nonneg_of_mul_nonneg_right this hd]
    · intro H
      linarith [mul_nonneg hd.le (sub_nonneg.2 H)]
  rw [lhs, h]
  exact ⟨fun H => ⟨neg_le_neg_iff.1 (H.1 () trivial), H.2 () trivial⟩, fun H => ⟨fun _ _ => neg_le_neg H.1, fun _ _ => H.2⟩⟩

theorem both_tie (φ : ℝ → ℝ) : valBoth a a c c φ t = valBoth a a c c φ t' := by unfold valBoth; ring

theorem split_both (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) (htt : t' < t) (less : a * c < b * s) (deeper : s < c) :
    (¬ ∀ φ, Chooser φ → valBoth a b c s φ t ≤ valBoth a b c s φ t') ∧ ¬ ∀ φ, Chooser φ → valBoth a b c s φ t' ≤ valBoth a b c s φ t := by
  refine ⟨fun H => absurd ((both_iff ha hb hc hs htt).1 H).1 (not_le.2 deeper), fun H => ?_⟩
  have := H id chooser_id
  simp only [valBoth, id] at this
  nlinarith [mul_pos (sub_pos.2 htt) (sub_pos.2 less)]

section Example

example (h0 : 0 ≤ t) (h1 : t ≤ 1) : Left 1 3 1 2 t ↔ t < 1 / 2 := by
  rw [left_iff one_pos (by norm_num) one_pos two_pos h0 h1]
  constructor
  · rintro ⟨h | h, -⟩ <;> linarith
  · exact fun h => ⟨Or.inr (by linarith), Or.inr (by linarith)⟩

example (h0 : 0 ≤ t) (h1 : t ≤ 1) : Left 1 3 2 1 t :=
  (left_iff one_pos (by norm_num) two_pos one_pos h0 h1).2 ⟨Or.inr (by linarith), Or.inr (by linarith)⟩

example : (∀ φ, Chooser φ → valBoth 1 3 1 2 φ (1 / 2) ≤ valBoth 1 3 1 2 φ 0) ∧ ¬ ∀ φ, Chooser φ → valBoth 1 3 2 1 φ (1 / 2) ≤ valBoth 1 3 2 1 φ 0 :=
  ⟨(both_iff one_pos (by norm_num) one_pos two_pos (by norm_num)).2 (by norm_num), (split_both one_pos (by norm_num) two_pos one_pos (by norm_num) (by norm_num) (by norm_num)).1⟩

end Example

end Lex.LotsOfProof
