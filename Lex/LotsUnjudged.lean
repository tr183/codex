import Lex.LossForLoss
import Lex.DrawRanges
import Lex.DrawBandOrder

open Set

namespace Lex.LotsUnjudged

open DrawRanges

variable {a b c s x y t : ℝ}

theorem affine_permitted_iff {V : (ℝ → ℝ) → ℝ → ℝ} {P Q : (ℝ → ℝ) → ℝ} (hV : ∀ φ t, V φ t = P φ + t * Q φ) :
    Permitted V t ↔ t ∈ Icc (0 : ℝ) 1 ∧ (t = 1 ∨ ¬ DrawRanges.Beats V 1 0) ∧ (t = 0 ∨ ¬ DrawRanges.Beats V 0 1) := by
  have up : ∀ u v : ℝ, v < u → (DrawRanges.Beats V u v ↔ DrawRanges.Beats V 1 0) := fun u v huv => by
    have h : 0 < u - v := sub_pos.2 huv
    unfold DrawRanges.Beats
    simp only [hV]
    refine and_congr (forall₂_congr fun φ _ => ?_) (exists_congr fun φ => and_congr_right fun _ => ?_)
    · constructor
      · intro g
        have : 0 ≤ (u - v) * Q φ := by linarith
        linarith [nonneg_of_mul_nonneg_right this h]
      · intro g
        linarith [mul_nonneg h.le (by linarith : 0 ≤ Q φ)]
    · constructor
      · intro g
        have : 0 < (u - v) * Q φ := by linarith
        linarith [(mul_pos_iff_of_pos_left h).1 this]
      · intro g
        linarith [mul_pos h (by linarith : 0 < Q φ)]
  have down : ∀ u v : ℝ, u < v → (DrawRanges.Beats V u v ↔ DrawRanges.Beats V 0 1) := fun u v huv => by
    have h : 0 < v - u := sub_pos.2 huv
    unfold DrawRanges.Beats
    simp only [hV]
    refine and_congr (forall₂_congr fun φ _ => ?_) (exists_congr fun φ => and_congr_right fun _ => ?_)
    · constructor
      · intro g
        have : 0 ≤ (v - u) * -Q φ := by linarith
        linarith [nonneg_of_mul_nonneg_right this h]
      · intro g
        linarith [mul_nonneg h.le (by linarith : 0 ≤ -Q φ)]
    · constructor
      · intro g
        have : 0 < (v - u) * -Q φ := by linarith
        linarith [(mul_pos_iff_of_pos_left h).1 this]
      · intro g
        linarith [mul_pos h (by linarith : 0 < -Q φ)]
  constructor
  · rintro ⟨ht, H⟩
    refine ⟨ht, ?_, ?_⟩
    · rcases ht.2.eq_or_lt with e | h
      · exact Or.inl e
      · exact Or.inr fun g => H 1 ⟨zero_le_one, le_rfl⟩ ((up 1 t h).2 g)
    · rcases ht.1.eq_or_lt with e | h
      · exact Or.inl e.symm
      · exact Or.inr fun g => H 0 ⟨le_rfl, zero_le_one⟩ ((down 0 t h).2 g)
  · rintro ⟨ht, h1, h0⟩
    refine ⟨ht, fun u hu hb => ?_⟩
    rcases lt_trichotomy u t with h | h | h
    · rcases h0 with e | e
      · linarith [hu.1]
      · exact e ((down u t h).1 hb)
    · obtain ⟨φ, -, g⟩ := hb.2
      rw [h] at g
      exact lt_irrefl _ g
    · rcases h1 with e | e
      · linarith [hu.2]
      · exact e ((up u t h).1 hb)

def neither (a b c s x y : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  a * ((1 - t) * φ (x - c) + t * φ x) + b * (t * φ (y - s) + (1 - t) * φ y)

def SecondBeats (a b c s x y : ℝ) : Prop :=
  (x - c ≤ y - s ∧ b * s ≤ a * c ∧ b * s ≤ a * (y - (x - c))) ∧ ¬ (b = a ∧ y = x ∧ s = c)

theorem neither_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) :
    Permitted (neither a b c s x y) t ↔ t ∈ Icc (0 : ℝ) 1 ∧ (t = 1 ∨ ¬ SecondBeats a b c s x y) ∧
      (t = 0 ∨ ¬ SecondBeats b a s c y x) := by
  rw [affine_permitted_iff (P := fun φ => a * φ (x - c) + b * φ y)
    (Q := fun φ => a * (φ x - φ (x - c)) - b * (φ y - φ (y - s))) fun φ t => by unfold neither; ring]
  have e1 : DrawRanges.Beats (neither a b c s x y) 1 0 ↔ SecondBeats a b c s x y := by
    unfold SecondBeats
    rw [← LossForLoss.loss_sup_iff hb ha.le hs hc.le]
    unfold DrawRanges.Beats neither
    refine and_congr (forall₂_congr fun φ _ => ?_) (exists_congr fun φ => and_congr_right fun _ => ?_) <;>
      constructor <;> intro g <;> linarith
  have e2 : DrawRanges.Beats (neither a b c s x y) 0 1 ↔ SecondBeats b a s c y x := by
    unfold SecondBeats
    rw [← LossForLoss.loss_sup_iff ha hb.le hc hs.le]
    unfold DrawRanges.Beats neither
    refine and_congr (forall₂_congr fun φ _ => ?_) (exists_congr fun φ => and_congr_right fun _ => ?_) <;>
      constructor <;> intro g <;> linarith
  rw [e1, e2]

theorem neither_level (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcs : c ≤ s) (tot : a * c ≤ b * s) (ne : ¬ (a = b ∧ c = s)) :
    Permitted (neither a b c s x x) t ↔ t = 0 := by
  rw [neither_iff ha hb hc (hc.trans_le hcs)]
  have h2 : SecondBeats b a s c x x := ⟨⟨by linarith, tot, by linarith⟩, fun h => ne ⟨h.1, h.2.2⟩⟩
  have h1 : ¬ SecondBeats a b c s x x := fun h => by
    have e : s = c := le_antisymm (by linarith [h.1.1]) hcs
    have e2 : b = a := by
      have h3 := h.1.2.1
      rw [e] at h3 tot
      exact le_antisymm (le_of_mul_le_mul_right h3 hc) (le_of_mul_le_mul_right tot hc)
    exact h.2 ⟨e2, rfl, e⟩
  constructor
  · rintro ⟨-, -, h⟩
    exact h.resolve_right fun g => g h2
  · rintro rfl
    exact ⟨⟨le_rfl, zero_le_one⟩, Or.inr h1, Or.inl rfl⟩

def mixed (a b c s x y : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ := a * ((1 - t) * φ (x - c) + t * φ x) + b * φ (y - t * s)

theorem beats_up_iff {u : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) (h : t < u) :
    DrawRanges.Beats (mixed a b c s x y) u t ↔ (x - c ≤ y - u * s ∧ b * s ≤ a * c ∧ b * s ≤ a * (c + (y - x) - t * s)) ∧
      ¬ (b = a * (u - t) ∧ y - t * s = x ∧ (u - t) * s = c) := by
  have hut := sub_pos.2 h
  have key := LossForLoss.loss_sup_iff (p := b) (q := a * (u - t)) (a := y - t * s) (b := x) (c := (u - t) * s) (h := c) hb
    (mul_pos ha hut).le (mul_pos hut hs) hc.le
  rw [show y - t * s - (u - t) * s = y - u * s by ring] at key
  have e : DrawRanges.Beats (mixed a b c s x y) u t ↔ ((∀ φ, Chooser φ → b * (φ (y - t * s) - φ (y - u * s)) ≤
      a * (u - t) * (φ x - φ (x - c))) ∧ ∃ φ, Chooser φ ∧ b * (φ (y - t * s) - φ (y - u * s)) <
        a * (u - t) * (φ x - φ (x - c))) := by
    unfold DrawRanges.Beats mixed
    refine and_congr (forall₂_congr fun φ _ => ?_) (exists_congr fun φ => and_congr_right fun _ => ?_) <;>
      constructor <;> intro g <;> linarith
  rw [e, key]
  refine and_congr_left fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · rw [show b * ((u - t) * s) = (u - t) * (b * s) by ring, show a * (u - t) * c = (u - t) * (a * c) by ring,
      mul_le_mul_iff_right₀ hut]
  · rw [show b * ((u - t) * s) = (u - t) * (b * s) by ring,
      show a * (u - t) * (y - t * s - (x - c)) = (u - t) * (a * (c + (y - x) - t * s)) by ring, mul_le_mul_iff_right₀ hut]

theorem beats_down_iff {u : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) (h : u < t) :
    DrawRanges.Beats (mixed a b c s x y) u t ↔ (y - t * s ≤ x - c ∧ a * c ≤ b * s ∧ a * (t - u) * c ≤ b * (x - (y - t * s))) ∧
      ¬ (a * (t - u) = b ∧ x = y - u * s ∧ c = (t - u) * s) := by
  have hut := sub_pos.2 h
  have key := LossForLoss.loss_sup_iff (p := a * (t - u)) (q := b) (a := x) (b := y - u * s) (c := c) (h := (t - u) * s)
    (mul_pos ha hut) hb.le hc (mul_pos hut hs).le
  rw [show y - u * s - (t - u) * s = y - t * s by ring] at key
  have e : DrawRanges.Beats (mixed a b c s x y) u t ↔ ((∀ φ, Chooser φ → a * (t - u) * (φ x - φ (x - c)) ≤
      b * (φ (y - u * s) - φ (y - t * s))) ∧ ∃ φ, Chooser φ ∧ a * (t - u) * (φ x - φ (x - c)) <
        b * (φ (y - u * s) - φ (y - t * s))) := by
    unfold DrawRanges.Beats mixed
    refine and_congr (forall₂_congr fun φ _ => ?_) (exists_congr fun φ => and_congr_right fun _ => ?_) <;>
      constructor <;> intro g <;> linarith
  rw [e, key]
  refine and_congr_left fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
  rw [show a * (t - u) * c = (t - u) * (a * c) by ring, show b * ((t - u) * s) = (t - u) * (b * s) by ring,
    mul_le_mul_iff_right₀ hut]

theorem mixed_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) :
    Permitted (mixed a b c s x y) t ↔ t ∈ Icc (0 : ℝ) 1 ∧ (t = 0 ∨ t * s < c + (y - x) ∨ b * s < a * c) ∧
      (t = 1 ∨ a * c < b * s ∨ a * (c + (y - x) - t * s) < b * s) := by
  constructor
  · rintro ⟨ht, H⟩
    refine ⟨ht, ?_, ?_⟩
    · by_contra hno
      simp only [not_or, not_lt] at hno
      obtain ⟨h0, h1, h2⟩ := hno
      have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
      have hac := mul_pos ha hc
      have hroom : 0 < b * (x - (y - t * s)) := mul_pos hb (by linarith)

      obtain ⟨ε, hε, h3, h4, h5⟩ : ∃ ε, 0 < ε ∧ ε ≤ t ∧ ε * s < c ∧ ε * (a * c) ≤ b * (x - (y - t * s)) := by
        refine ⟨min t (min (c / s / 2) (b * (x - (y - t * s)) / (a * c))), ?_, min_le_left _ _, ?_, ?_⟩
        · exact lt_min ht0 (lt_min (by positivity) (div_pos hroom hac))
        · have : min t (min (c / s / 2) (b * (x - (y - t * s)) / (a * c))) ≤ c / s / 2 :=
            (min_le_right _ _).trans (min_le_left _ _)
          calc _ ≤ c / s / 2 * s := mul_le_mul_of_nonneg_right this hs.le
            _ = c / 2 := by field_simp
            _ < c := by linarith
        · have : min t (min (c / s / 2) (b * (x - (y - t * s)) / (a * c))) ≤ b * (x - (y - t * s)) / (a * c) :=
            (min_le_right _ _).trans (min_le_right _ _)
          calc _ ≤ b * (x - (y - t * s)) / (a * c) * (a * c) := mul_le_mul_of_nonneg_right this hac.le
            _ = _ := by field_simp
      refine H (t - ε) ⟨by linarith, by linarith [ht.2]⟩ ((beats_down_iff ha hb hc hs (by linarith)).2
        ⟨⟨by linarith, h2, ?_⟩, fun g => ?_⟩)
      · rw [show t - (t - ε) = ε by ring]; linarith
      · have := g.2.2
        rw [show t - (t - ε) = ε by ring] at this
        linarith
    · by_contra hno
      simp only [not_or, not_lt] at hno
      obtain ⟨h1, h2, h3⟩ := hno
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 h1
      have hbs := mul_pos hb hs
      have hroom : 0 < c + (y - x) - t * s := by
        by_contra hn
        linarith [mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.1 hn)]
      obtain ⟨ε, hε, h4, h5, h6⟩ : ∃ ε, 0 < ε ∧ ε ≤ 1 - t ∧ ε * s < c ∧ ε * s ≤ c + (y - x) - t * s := by
        refine ⟨min (1 - t) (min (c / s / 2) ((c + (y - x) - t * s) / s)), ?_, min_le_left _ _, ?_, ?_⟩
        · exact lt_min (by linarith) (lt_min (by positivity) (div_pos hroom hs))
        · have : min (1 - t) (min (c / s / 2) ((c + (y - x) - t * s) / s)) ≤ c / s / 2 :=
            (min_le_right _ _).trans (min_le_left _ _)
          calc _ ≤ c / s / 2 * s := mul_le_mul_of_nonneg_right this hs.le
            _ = c / 2 := by field_simp
            _ < c := by linarith
        · have : min (1 - t) (min (c / s / 2) ((c + (y - x) - t * s) / s)) ≤ (c + (y - x) - t * s) / s :=
            (min_le_right _ _).trans (min_le_right _ _)
          calc _ ≤ (c + (y - x) - t * s) / s * s := mul_le_mul_of_nonneg_right this hs.le
            _ = _ := by field_simp
      refine H (t + ε) ⟨by linarith [ht.1], by linarith⟩ ((beats_up_iff ha hb hc hs (by linarith)).2
        ⟨⟨by linarith, h2, h3⟩, fun g => ?_⟩)
      have := g.2.2
      rw [show t + ε - t = ε by ring] at this
      linarith
  · rintro ⟨ht, h1, h2⟩
    refine ⟨ht, fun u hu hbeat => ?_⟩
    rcases lt_trichotomy u t with h | h | h
    · obtain ⟨⟨g1, g2, -⟩, -⟩ := (beats_down_iff ha hb hc hs h).1 hbeat
      rcases h1 with e | e | e
      · linarith [hu.1]
      · linarith
      · linarith
    · obtain ⟨φ, -, g⟩ := hbeat.2
      rw [h] at g
      exact lt_irrefl _ g
    · obtain ⟨⟨-, g2, g3⟩, -⟩ := (beats_up_iff ha hb hc hs h).1 hbeat
      rcases h2 with e | e | e
      · linarith [hu.2]
      · linarith
      · linarith

theorem mixed_tie (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hs : 0 < s) (tie : a * c = b * s) :
    Permitted (mixed a b c s x x) t ↔ 0 < t ∧ t ≤ 1 := by
  rw [mixed_iff ha (ha.trans hab) hc hs, sub_self, add_zero]
  have hsc : s < c := by
    by_contra hn
    have := mul_lt_mul_of_pos_right hab hs
    linarith [mul_le_mul_of_nonneg_left (not_lt.1 hn) ha.le]
  constructor
  · rintro ⟨ht, -, h⟩
    refine ⟨lt_of_le_of_ne ht.1 fun e => ?_, ht.2⟩
    rcases h with h | h | h
    · linarith
    · linarith
    · rw [← e, zero_mul, sub_zero] at h; linarith
  · rintro ⟨h0, h1⟩
    refine ⟨⟨h0.le, h1⟩, Or.inr (Or.inl ?_), Or.inr (Or.inr ?_)⟩
    · linarith [mul_le_mul_of_nonneg_right h1 hs.le]
    · have := mul_pos ha (mul_pos h0 hs)
      linarith

theorem mixed_even (ha : 0 < a) (hc : 0 < c) : Permitted (mixed a a c c x x) t ↔ 0 < t ∧ t < 1 := by
  rw [mixed_iff ha ha hc hc, sub_self, add_zero]
  constructor
  · rintro ⟨ht, h1, h2⟩
    refine ⟨lt_of_le_of_ne ht.1 fun e => ?_, lt_of_le_of_ne ht.2 fun e => ?_⟩
    · rcases h2 with h | h | h
      · linarith
      · linarith
      · rw [← e, zero_mul, sub_zero] at h; linarith
    · rcases h1 with h | h | h
      · linarith
      · rw [e, one_mul] at h; linarith
      · linarith
  · rintro ⟨h0, h1⟩
    refine ⟨⟨h0.le, h1.le⟩, Or.inr (Or.inl ?_), Or.inr (Or.inr ?_)⟩
    · linarith [mul_lt_mul_of_pos_right h1 hc]
    · have := mul_pos ha (mul_pos h0 hc)
      linarith

section Outside

open MinCascade DrawBandOrder

variable {Suff Free Rights : ℝ → Prop} {S : Set ℝ} {start k m : ℝ}

theorem floor_outside_alone (hS : S ⊆ Icc 0 1) (h0 : (0 : ℝ) ∈ S)
    (hc : ∀ P ∈ [Suff, Free, Rights], ∀ a ∈ S, ∀ b ∈ S, P a → P b) (hk : 0 < k) (outside : start - k < m) :
    undom [Suff, Free, Rights, FloorR (min m (start - k)) (min m start) (min m start)] S = {0} :=
  floor_zero_alone Suff Free Rights S hS h0 hc
    (lt_min ((min_le_right _ _).trans_lt outside) ((min_le_right _ _).trans_lt (by linarith))) le_rfl

theorem floor_outside_every (hc : ∀ P ∈ [Suff, Free, Rights], ∀ a ∈ S, ∀ b ∈ S, P a → P b) (outside : m ≤ start - k) :
    undom [Suff, Free, Rights, FloorR (min m (start - k)) (min m start) (min m start)] S = S := by
  rw [undom_floor_only _ _ _ _ _ hc]
  ext t
  refine ⟨fun h => h.1, fun h => ⟨h, Or.inl ⟨fun _ => le_rfl, fun _ => ?_⟩⟩⟩
  exact le_min (min_le_left _ _) ((min_le_left _ _).trans outside)

end Outside

example : MinCascade.undom [fun _ => True, fun _ => True, fun _ => True, DrawBandOrder.FloorR (min 3 (5 - 4)) (min 3 5) (min 3 5)]
      (Icc (0 : ℝ) 1) = {0} ∧
    MinCascade.undom [fun _ => True, fun _ => True, fun _ => True, DrawBandOrder.FloorR (min 1 (5 - 4)) (min 1 5) (min 1 5)]
      (Icc (0 : ℝ) 1) = Icc 0 1 :=
  ⟨floor_outside_alone subset_rfl ⟨le_rfl, zero_le_one⟩ (by simp) (by norm_num) (by norm_num),
    floor_outside_every (by simp) (by norm_num)⟩

example : ¬ Permitted (mixed (3 / 4) 1 1 (1 / 2) 0 0) (1 / 2) ∧ Permitted (mixed (3 / 4) 1 1 (1 / 2) 0 0) 1 :=
  ⟨fun h => by
      have := (mixed_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h
      norm_num at this,
    (mixed_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)⟩

example : Permitted (mixed (1 / 2) 1 1 (1 / 2) 0 0) (1 / 2) ∧ ¬ Permitted (mixed (1 / 2) 1 1 (1 / 2) 0 0) 0 :=
  ⟨(mixed_tie (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    fun h => lt_irrefl _ ((mixed_tie (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h).1⟩

example : Permitted (mixed 1 1 1 1 0 0) (1 / 2) ∧ ¬ Permitted (mixed 1 1 1 1 0 0) 0 ∧ ¬ Permitted (mixed 1 1 1 1 0 0) 1 :=
  ⟨(mixed_even one_pos one_pos).2 (by norm_num), fun h => lt_irrefl _ ((mixed_even one_pos one_pos).1 h).1,
    fun h => lt_irrefl _ ((mixed_even one_pos one_pos).1 h).2⟩

example : (∀ t, Permitted (neither 2 1 1 2 0 0) t ↔ t = 0) ∧ ∀ t ∈ Icc (0 : ℝ) 1, Permitted (neither 3 1 1 2 0 0) t :=
  ⟨fun _ => neither_level (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fun t ht => (neither_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      ⟨ht, Or.inr fun h => by have := h.1.1; norm_num at this, Or.inr fun h => by have := h.1.2.1; norm_num at this⟩⟩

end Lex.LotsUnjudged
