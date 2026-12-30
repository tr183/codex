import Lex.OneGainsOneLoses

namespace Lex.PartsOfTheRest

open Contract OneGainsOneLoses

variable {W m d c r x y : ℝ}

def cause (d c r x : ℝ) : ℝ := d - x - r * (c - x)

def payer (c r x : ℝ) : ℝ := -(r * (c - x))

def Superior (W m d c r y x : ℝ) : Prop :=
  (∀ φ, Chooser φ → W * φ (cause d c r x) + m * φ (payer c r x) ≤ W * φ (cause d c r y) + m * φ (payer c r y)) ∧
    ∃ φ, Chooser φ ∧ W * φ (cause d c r x) + m * φ (payer c r x) < W * φ (cause d c r y) + m * φ (payer c r y)

theorem more_iff (hW : 0 < W) (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1) (hxy : x < y) :
    Superior W m d c r y x ↔ (y - r * (y - x) ≤ d ∧ W * ((1 - r) * (y - x)) ≤ m * min (r * (y - x)) (d - x)) ∧ ¬ (y - r * (y - x) = d ∧ m = W ∧ r = 1 / 2) := by
  have hyx : 0 < y - x := sub_pos.2 hxy
  have h := trade_sup_iff (m := m) (n := W) (a := payer c r x) (g := r * (y - x)) (b := cause d c r y) (d := (1 - r) * (y - x)) hm.le hW (by positivity) (mul_pos (by linarith) hyx)
  have e1 : cause d c r y + (1 - r) * (y - x) = cause d c r x := by unfold cause; ring
  have e2 : payer c r x + r * (y - x) = payer c r y := by unfold payer; ring
  rw [e1, e2] at h
  have e3 : cause d c r x - payer c r x = d - x := by unfold cause payer; ring
  rw [e3] at h
  have e4 : payer c r x ≤ cause d c r y ↔ y - r * (y - x) ≤ d := by unfold cause payer; constructor <;> intro h <;> linarith
  have e5 : payer c r x = cause d c r y ↔ y - r * (y - x) = d := by unfold cause payer; constructor <;> intro h <;> linarith
  have e6 : r * (y - x) = (1 - r) * (y - x) ↔ r = 1 / 2 := by
    rw [mul_left_inj' hyx.ne']; constructor <;> intro h <;> linarith
  rw [e4, e5, e6] at h
  rw [← h]
  unfold Superior
  simp only [add_comm (W * _) (m * _)]

theorem less_iff (hW : 0 < W) (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1) (hxy : y < x) :
    Superior W m d c r y x ↔ (d ≤ x - r * (x - y) ∧ m * (r * (x - y)) ≤ W * min ((1 - r) * (x - y)) (x - d)) ∧ ¬ (d = x - r * (x - y) ∧ W = m ∧ r = 1 / 2) := by
  have hyx : 0 < x - y := sub_pos.2 hxy
  have h := trade_sup_iff (m := W) (n := m) (a := cause d c r x) (g := (1 - r) * (x - y)) (b := payer c r y) (d := r * (x - y)) hW.le hm (mul_pos (by linarith) hyx).le (by positivity)
  have e1 : cause d c r x + (1 - r) * (x - y) = cause d c r y := by unfold cause; ring
  have e2 : payer c r y + r * (x - y) = payer c r x := by unfold payer; ring
  rw [e1, e2] at h
  have e3 : payer c r x - cause d c r x = x - d := by unfold cause payer; ring
  rw [e3] at h
  have e4 : cause d c r x ≤ payer c r y ↔ d ≤ x - r * (x - y) := by unfold cause payer; constructor <;> intro h <;> linarith
  have e5 : cause d c r x = payer c r y ↔ d = x - r * (x - y) := by unfold cause payer; constructor <;> intro h <;> linarith
  have e6 : (1 - r) * (x - y) = r * (x - y) ↔ r = 1 / 2 := by
    rw [mul_left_inj' hyx.ne']; constructor <;> intro h <;> linarith
  rw [e4, e5, e6] at h
  exact h

theorem left_iff (hW : 0 < W) (hm : 0 < m) (hr0 : 0 < r) (hr1 : r < 1) (hx : x ∈ Set.Icc 0 c) :
    (¬ ∃ y ∈ Set.Icc 0 c, Superior W m d c r y x) ↔ (W ≤ r * (W + m) → max 0 (min d c) ≤ x) ∧ (r * (W + m) ≤ W → x ≤ max 0 (min d c)) := by
  have h1r : 0 < 1 - r := by linarith
  constructor
  · intro h
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · by_contra hc
      rw [not_le, lt_max_iff] at hc
      have hk : x < min d c := hc.resolve_left (not_lt.2 hx.1)
      obtain ⟨hd, hc'⟩ := lt_min_iff.1 hk

      obtain ⟨e, he0, he1, he2, he3⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ c - x ∧ e < d - x ∧ r * e ≤ d - x :=
        ⟨min (c - x) ((d - x) / 2), lt_min (by linarith) (by linarith), min_le_left _ _, (min_le_right _ _).trans_lt (by linarith), by
          have : min (c - x) ((d - x) / 2) ≤ (d - x) / 2 := min_le_right _ _
          nlinarith⟩
      refine h ⟨x + e, ⟨by linarith [hx.1], by linarith⟩, (more_iff hW hm hr0 hr1 (by linarith)).2 ⟨⟨?_, ?_⟩, fun h' => ?_⟩⟩
      · have : 0 < r * e := mul_pos hr0 he0
        rw [add_sub_cancel_left]; linarith
      · rw [add_sub_cancel_left, min_eq_left he3]; nlinarith
      · have h1 := h'.1; rw [add_sub_cancel_left] at h1
        have : 0 < r * e := mul_pos hr0 he0
        linarith
    · by_contra hc
      rw [not_le, max_lt_iff, min_lt_iff] at hc
      have hd : d < x := hc.2.resolve_right (not_lt.2 hx.2)
      obtain ⟨e, he0, he1, he2, he3⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ x ∧ e < x - d ∧ (1 - r) * e ≤ x - d :=
        ⟨min x ((x - d) / 2), lt_min hc.1 (by linarith), min_le_left _ _, (min_le_right _ _).trans_lt (by linarith), by
          have : min x ((x - d) / 2) ≤ (x - d) / 2 := min_le_right _ _
          have h0 : 0 < min x ((x - d) / 2) := lt_min hc.1 (by linarith)
          nlinarith⟩
      have he4 : r * e < x - d := lt_of_le_of_lt (by nlinarith) he2
      refine h ⟨x - e, ⟨by linarith, by linarith [hx.2]⟩, (less_iff hW hm hr0 hr1 (by linarith)).2 ⟨⟨?_, ?_⟩, fun h' => ?_⟩⟩
      · rw [sub_sub_cancel]; linarith
      · rw [sub_sub_cancel, min_eq_left he3]; nlinarith
      · have h1 := h'.1; rw [sub_sub_cancel] at h1; linarith
  · rintro ⟨h1, h2⟩ ⟨y, hy, hs⟩
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · have hyx : 0 < y - x := sub_pos.2 hxy
      obtain ⟨⟨h3, h4⟩, -⟩ := (more_iff hW hm hr0 hr1 hxy).1 hs
      have h5 : W * ((1 - r) * (y - x)) ≤ m * (r * (y - x)) := h4.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hm.le)
      have h6 : W ≤ r * (W + m) := by
        have : 0 ≤ (m * r - W * (1 - r)) * (y - x) := by linarith
        have := nonneg_of_mul_nonneg_left this hyx
        linarith
      have h7 := h1 h6
      have h8 : min d c ≤ x := (le_max_right _ _).trans h7
      rcases min_le_iff.1 h8 with h9 | h9
      · nlinarith
      · linarith [hy.2]
    · obtain ⟨-, φ, -, h3⟩ := hs; exact lt_irrefl _ h3
    · have hyx : 0 < x - y := sub_pos.2 hxy
      obtain ⟨⟨h3, h4⟩, -⟩ := (less_iff hW hm hr0 hr1 hxy).1 hs
      have h5 : m * (r * (x - y)) ≤ W * ((1 - r) * (x - y)) := h4.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hW.le)
      have h6 : r * (W + m) ≤ W := by
        have : 0 ≤ (W * (1 - r) - m * r) * (x - y) := by linarith
        have := nonneg_of_mul_nonneg_left this hyx
        linarith
      rcases le_max_iff.1 (h2 h6) with h9 | h9
      · linarith [hy.1]
      · nlinarith [h9.trans (min_le_left _ _), mul_pos hr0 hyx]

theorem whole_alone (hW : 0 < W) (hm : 0 < m) (hr : 1 ≤ r) (hx : x ∈ Set.Icc 0 c) : (¬ ∃ y ∈ Set.Icc 0 c, Superior W m d c r y x) ↔ x = c := by
  have mono : ∀ u v, u ≤ v → cause d c r u ≤ cause d c r v ∧ payer c r u ≤ payer c r v := fun u v h => by
    unfold cause payer; constructor <;> nlinarith
  constructor
  · intro h
    by_contra hne
    have hlt : x < c := lt_of_le_of_ne hx.2 hne
    obtain ⟨h1, h2⟩ := mono x c hx.2
    have h3 : payer c r x < payer c r c := by unfold payer; nlinarith
    refine h ⟨c, ⟨hx.1.trans hx.2, le_rfl⟩, fun φ hφ => add_le_add (mul_le_mul_of_nonneg_left (hφ.1 h1) hW.le) (mul_le_mul_of_nonneg_left (hφ.1 h2) hm.le), id, chooser_id, ?_⟩
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hW.le) (mul_lt_mul_of_pos_left h3 hm)
  · rintro rfl ⟨y, hy, -, φ, hφ, h⟩
    obtain ⟨h1, h2⟩ := mono y x hy.2
    exact absurd h (not_lt.2 (add_le_add (mul_le_mul_of_nonneg_left (hφ.1 h1) hW.le) (mul_le_mul_of_nonneg_left (hφ.1 h2) hm.le)))

end Lex.PartsOfTheRest
