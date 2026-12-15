import Lex.ChooserFacts

namespace Lex
namespace General
namespace Thresholds

section Drops

variable {w a b c H : ℝ}

theorem weighted_drops_iff (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hH : 0 ≤ H) :
    (∀ φ : ℝ → ℝ, Chooser φ → a * (φ w - φ (w - c)) ≤ b * (φ w - φ (w - H))) ↔
      a = 0 ∨ (c ≤ H ∧ a * c ≤ b * H) := by
  rw [Chooser.drops_iff ha hb hc hH]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h]; exact hH, by rw [h, mul_zero]; exact mul_nonneg hb hH⟩
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem weighted_drops_iff_of_pos (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hH : 0 ≤ H) :
    (∀ φ : ℝ → ℝ, Chooser φ → a * (φ w - φ (w - c)) ≤ b * (φ w - φ (w - H))) ↔ c ≤ H ∧ a * c ≤ b * H := by
  rw [weighted_drops_iff ha.le hb hc hH, or_iff_right ha.ne']

theorem le_iff_of_drops {U V : (ℝ → ℝ) → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (e : ∀ φ, V φ - U φ = b * (φ w - φ (w - H)) - a * (φ w - φ (w - c))) :
    (∀ φ : ℝ → ℝ, Chooser φ → U φ ≤ V φ) ↔ a = 0 ∨ (c ≤ H ∧ a * c ≤ b * H) := by
  rw [← weighted_drops_iff (w := w) ha hb hc hH]
  refine forall₂_congr fun φ _ => ?_
  have := e φ
  constructor <;> intro h <;> linarith

theorem le_iff_of_drops_pos {U V : (ℝ → ℝ) → ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (e : ∀ φ, V φ - U φ = b * (φ w - φ (w - H)) - a * (φ w - φ (w - c))) :
    (∀ φ : ℝ → ℝ, Chooser φ → U φ ≤ V φ) ↔ c ≤ H ∧ a * c ≤ b * H := by
  rw [le_iff_of_drops ha.le hb hc hH e, or_iff_right ha.ne']

end Drops

section Pair

theorem pair_le {φ : ℝ → ℝ} (hφ : Chooser φ) {a b a' b' : ℝ} (hm : min a b ≤ min a' b') (hs : a + b ≤ a' + b') :
    φ a + φ b ≤ φ a' + φ b' := by
  have h := Chooser.two_point_spread hφ (a := min a b) (b := min a' b') (c := max a' b') (d := max a b) hm
    (hm.trans min_le_max) (by rw [min_add_max, min_add_max]; exact hs)
  have e : ∀ x y : ℝ, φ (min x y) + φ (max x y) = φ x + φ y := fun x y => by
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy, max_eq_right hxy]
    · rw [min_eq_right hxy, max_eq_left hxy, add_comm]
  rw [e, e] at h
  exact h

theorem pair_iff {a b a' b' : ℝ} :
    (∀ φ : ℝ → ℝ, Chooser φ → φ a + φ b ≤ φ a' + φ b') ↔ min a b ≤ min a' b' ∧ a + b ≤ a' + b' := by
  refine ⟨fun h => ⟨?_, by simpa using h id chooser_id⟩, fun h φ hφ => pair_le hφ h.1 h.2⟩
  by_contra hn
  rw [not_le] at hn
  obtain ⟨m, hm⟩ : ∃ m, m = min a b := ⟨_, rfl⟩
  rw [← hm] at hn
  have h1 : min a m + min b m ≤ min a' m + min b' m := h (fun x => min x m) (chooser_min m)
  have hma : m ≤ a := by rw [hm]; exact min_le_left a b
  have hmb : m ≤ b := by rw [hm]; exact min_le_right a b
  rw [min_eq_right hma, min_eq_right hmb] at h1
  have k1 := min_le_right a' m
  have k2 := min_le_right b' m
  rcases le_total a' b' with h' | h'
  · rw [min_eq_left h'] at hn
    linarith [min_le_left a' m]
  · rw [min_eq_right h'] at hn
    linarith [min_le_left b' m]

end Pair

section Mean

variable {p x y z : ℝ}

theorem mean_le_iff (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ φ : ℝ → ℝ, Chooser φ → p * φ x + (1 - p) * φ y ≤ φ z) ↔ p * x + (1 - p) * y ≤ z :=
  ⟨fun h => by simpa using h id chooser_id, fun hm φ hφ => (Chooser.jensen2 hφ hp0 hp1).trans (hφ.1 hm)⟩

theorem le_iff_of_mean {U V : (ℝ → ℝ) → ℝ} {s : ℝ} (hs : 0 < s) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (e : ∀ φ, V φ - U φ = s * (φ z - (p * φ x + (1 - p) * φ y))) :
    (∀ φ : ℝ → ℝ, Chooser φ → U φ ≤ V φ) ↔ p * x + (1 - p) * y ≤ z := by
  rw [← mean_le_iff hp0 hp1]
  refine forall₂_congr fun φ _ => ?_
  have := e φ
  constructor
  · intro h
    by_contra hn
    rw [not_le] at hn
    have := mul_neg_of_pos_of_neg hs (sub_neg.2 hn)
    linarith
  · intro h
    have := mul_nonneg hs.le (sub_nonneg.2 h)
    linarith

end Mean

end Thresholds
end General
end Lex
