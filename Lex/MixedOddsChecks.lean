import Lex.CheckFundingAPG
import Lex.BurdenDraw

noncomputable section

open Finset

namespace Lex.MixedOddsChecks

open VertexSearch BurdenDraw

section Mixed

def u0 (x : ℝ) : ℝ := -(1 / 2) * (1 - x)
def u1 (x : ℝ) : ℝ := -(5 / 6) * (1 - x)
def u2 (x : ℝ) : ℝ := -(3 / 4) * x
def u3 (x : ℝ) : ℝ := -(7 / 12) * x

def mixed : Data (Fin 2) Unit Empty (fun _ => Fin 4) where
  a := fun _ _ => 1
  X := fun _ => ![![-(1 / 2), 0], ![-(5 / 6), 0], ![0, -(3 / 4)], ![0, -(7 / 12)]]
  R := fun r => r.elim

theorem cap_draw (x t : ℝ) :
    mixed.cap () (draw x) t = min (u0 x) t + min (u1 x) t + min (u2 x) t + min (u3 x) t := by
  simp only [Data.cap, Data.x, Fin.sum_univ_four, Fin.sum_univ_two, mixed, draw, u0, u1, u2, u3]
  simp
  ring_nf

theorem total (x : ℝ) : u0 x + u1 x + u2 x + u3 x = -(4 / 3) := by
  unfold u0 u1 u2 u3; ring

theorem overall : ((1 : ℝ) / 4 + 5 / 12) / 2 = 1 / 3 ∧ (1 / 3 : ℝ) * 2 = (1 - 1 / 3) * 1 := by
  constructor <;> norm_num

theorem weak_of (x y : ℝ) (h : ∀ t, min (u0 x) t + min (u1 x) t + min (u2 x) t + min (u3 x) t ≤
    min (u0 y) t + min (u1 y) t + min (u2 y) t + min (u3 y) t) : mixed.Weak () (draw y) (draw x) := by
  intro t; rw [cap_draw, cap_draw]; exact h t

theorem strict_of (x y t : ℝ) (h : min (u0 x) t + min (u1 x) t + min (u2 x) t + min (u3 x) t <
    min (u0 y) t + min (u1 y) t + min (u2 y) t + min (u3 y) t) : mixed.Strict () (draw y) (draw x) :=
  ⟨t, by rw [cap_draw, cap_draw]; exact h⟩

theorem beats_of {x y : ℝ} (hw : mixed.Weak () (draw y) (draw x)) (hs : mixed.Strict () (draw y) (draw x)) :
    mixed.Beats {()} (draw y) (draw x) :=
  ⟨fun m _ => by cases m; exact hw, (), mem_singleton_self _, hs⟩

theorem levels (x : ℝ) : u0 x = -(1 / 2) + x / 2 ∧ u1 x = -(5 / 6) + 5 * x / 6 ∧ u2 x = -(3 * x / 4) ∧
    u3 x = -(7 * x / 12) := by
  unfold u0 u1 u2 u3; refine ⟨by ring, by ring, by ring, by ring⟩

theorem beaten_low {x : ℝ} (_h0 : 0 ≤ x) (hx : x < 6 / 13) : mixed.Beats {()} (draw (6 / 13)) (draw x) := by
  obtain ⟨l0, l1, l2, l3⟩ := levels x
  obtain ⟨e0, e1, e2, e3⟩ := levels (6 / 13)
  refine beats_of (weak_of _ _ fun t => ?_) (strict_of _ _ (-7 / 26) ?_)
  · have a0 := min_le_left (u0 x) t; have b0 := min_le_right (u0 x) t
    have a1 := min_le_left (u1 x) t; have b1 := min_le_right (u1 x) t
    have a2 := min_le_left (u2 x) t; have b2 := min_le_right (u2 x) t
    have a3 := min_le_left (u3 x) t; have b3 := min_le_right (u3 x) t
    rcases min_cases (u0 (6 / 13)) t with ⟨c0, d0⟩ | ⟨c0, d0⟩ <;>
    rcases min_cases (u1 (6 / 13)) t with ⟨c1, d1⟩ | ⟨c1, d1⟩ <;>
    rcases min_cases (u2 (6 / 13)) t with ⟨c2, d2⟩ | ⟨c2, d2⟩ <;>
    rcases min_cases (u3 (6 / 13)) t with ⟨c3, d3⟩ | ⟨c3, d3⟩ <;>
    linarith
  · have a0 := min_le_left (u0 x) (-7 / 26); have b0 := min_le_right (u0 x) (-7 / 26)
    have a1 := min_le_left (u1 x) (-7 / 26); have b1 := min_le_right (u1 x) (-7 / 26)
    have a2 := min_le_left (u2 x) (-7 / 26); have b2 := min_le_right (u2 x) (-7 / 26)
    have a3 := min_le_left (u3 x) (-7 / 26); have b3 := min_le_right (u3 x) (-7 / 26)
    rcases min_cases (u0 (6 / 13)) (-7 / 26) with ⟨c0, d0⟩ | ⟨c0, d0⟩ <;>
    rcases min_cases (u1 (6 / 13)) (-7 / 26) with ⟨c1, d1⟩ | ⟨c1, d1⟩ <;>
    rcases min_cases (u2 (6 / 13)) (-7 / 26) with ⟨c2, d2⟩ | ⟨c2, d2⟩ <;>
    rcases min_cases (u3 (6 / 13)) (-7 / 26) with ⟨c3, d3⟩ | ⟨c3, d3⟩ <;>
    linarith

theorem beaten_high {x : ℝ} (hx : 10 / 17 < x) (_h1 : x ≤ 1) : mixed.Beats {()} (draw (10 / 17)) (draw x) := by
  obtain ⟨l0, l1, l2, l3⟩ := levels x
  obtain ⟨e0, e1, e2, e3⟩ := levels (10 / 17)
  refine beats_of (weak_of _ _ fun t => ?_) (strict_of _ _ (-35 / 102) ?_)
  · have a0 := min_le_left (u0 x) t; have b0 := min_le_right (u0 x) t
    have a1 := min_le_left (u1 x) t; have b1 := min_le_right (u1 x) t
    have a2 := min_le_left (u2 x) t; have b2 := min_le_right (u2 x) t
    have a3 := min_le_left (u3 x) t; have b3 := min_le_right (u3 x) t
    rcases min_cases (u0 (10 / 17)) t with ⟨c0, d0⟩ | ⟨c0, d0⟩ <;>
    rcases min_cases (u1 (10 / 17)) t with ⟨c1, d1⟩ | ⟨c1, d1⟩ <;>
    rcases min_cases (u2 (10 / 17)) t with ⟨c2, d2⟩ | ⟨c2, d2⟩ <;>
    rcases min_cases (u3 (10 / 17)) t with ⟨c3, d3⟩ | ⟨c3, d3⟩ <;>
    linarith
  · have a0 := min_le_left (u0 x) (-35 / 102); have b0 := min_le_right (u0 x) (-35 / 102)
    have a1 := min_le_left (u1 x) (-35 / 102); have b1 := min_le_right (u1 x) (-35 / 102)
    have a2 := min_le_left (u2 x) (-35 / 102); have b2 := min_le_right (u2 x) (-35 / 102)
    have a3 := min_le_left (u3 x) (-35 / 102); have b3 := min_le_right (u3 x) (-35 / 102)
    rcases min_cases (u0 (10 / 17)) (-35 / 102) with ⟨c0, d0⟩ | ⟨c0, d0⟩ <;>
    rcases min_cases (u1 (10 / 17)) (-35 / 102) with ⟨c1, d1⟩ | ⟨c1, d1⟩ <;>
    rcases min_cases (u2 (10 / 17)) (-35 / 102) with ⟨c2, d2⟩ | ⟨c2, d2⟩ <;>
    rcases min_cases (u3 (10 / 17)) (-35 / 102) with ⟨c3, d3⟩ | ⟨c3, d3⟩ <;>
    linarith

theorem justified_band {x : ℝ} (hl : 6 / 13 ≤ x) (hh : x ≤ 10 / 17) : mixed.Justified {()} (draw x) := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hl
  have hx1 : x ≤ 1 := le_trans hh (by norm_num)
  refine ⟨draw_mem hx0 hx1, fun q hq hb => ?_⟩
  obtain ⟨hw, m, -, hs⟩ := hb
  obtain ⟨-, -, hqe⟩ := mem_simplex.1 hq
  have hW : mixed.Weak () (draw (q 1)) (draw x) := by
    have := hw () (mem_singleton_self _); rwa [hqe] at this
  obtain ⟨l0, l1, l2, l3⟩ := levels x
  rcases lt_trichotomy x (q 1) with hxy | hxy | hxy
  ·
    generalize q 1 = y at hW hxy
    obtain ⟨k0, k1, k2, k3⟩ := levels y
    have h := hW (u3 x)
    rw [cap_draw, cap_draw] at h
    rw [min_eq_right (show u3 x ≤ u0 x by linarith), min_eq_left (show u1 x ≤ u3 x by linarith),
      min_eq_left (show u2 x ≤ u3 x by linarith), min_self] at h
    have := min_le_left (u1 y) (u3 x); have := min_le_left (u2 y) (u3 x)
    have := min_le_left (u3 y) (u3 x); have := min_le_right (u0 y) (u3 x)
    linarith
  · have e : q = draw x := by rw [hqe, ← hxy]
    rw [e] at hs
    obtain ⟨t, ht⟩ := hs
    exact lt_irrefl _ ht
  ·
    generalize q 1 = y at hW hxy
    obtain ⟨k0, k1, k2, k3⟩ := levels y
    have key : ∀ t, u1 x ≤ t → u2 x ≤ t → t ≤ u0 x → t ≤ u3 x →
        mixed.cap () (draw x) t = u1 x + u2 x + 2 * t := by
      intro t h1 h2 h0 h3
      rw [cap_draw, min_eq_right h0, min_eq_left h1, min_eq_left h2, min_eq_right h3]; ring
    rcases le_total (u1 x) (u2 x) with h12 | h12
    · have h := hW (u2 x)
      rw [key _ h12 le_rfl (by linarith) (by linarith), cap_draw] at h
      have := min_le_left (u1 y) (u2 x); have := min_le_left (u2 y) (u2 x)
      have := min_le_right (u0 y) (u2 x); have := min_le_right (u3 y) (u2 x)
      linarith
    · have h := hW (u1 x)
      rw [key _ le_rfl h12 (by linarith) (by linarith), cap_draw] at h
      have := min_le_left (u1 y) (u1 x); have := min_le_left (u2 y) (u1 x)
      have := min_le_right (u0 y) (u1 x); have := min_le_right (u3 y) (u1 x)
      linarith

theorem mixed_justified_iff {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    mixed.Justified {()} (draw x) ↔ 6 / 13 ≤ x ∧ x ≤ 10 / 17 := by
  constructor
  · intro hj
    by_contra hn
    rcases not_and_or.1 hn with h | h
    · exact hj.2 _ (draw_mem (by norm_num) (by norm_num)) (beaten_low h0 (not_le.1 h))
    · exact hj.2 _ (draw_mem (by norm_num) (by norm_num)) (beaten_high (not_le.1 h) h1)
  · rintro ⟨hl, hh⟩; exact justified_band hl hh

theorem mixed_justified_half : mixed.Justified {()} (draw (1 / 2)) := justified_band (by norm_num) (by norm_num)

theorem mixed_justified_ends :
    mixed.Justified {()} (draw (6 / 13)) ∧ mixed.Justified {()} (draw (10 / 17)) :=
  ⟨justified_band le_rfl (by norm_num), justified_band (by norm_num) le_rfl⟩

theorem mixed_half_beats_two_thirds : mixed.Beats {()} (draw (1 / 2)) (draw (2 / 3)) := by
  obtain ⟨l0, l1, l2, l3⟩ := levels (2 / 3)
  obtain ⟨e0, e1, e2, e3⟩ := levels (1 / 2)
  refine beats_of (weak_of _ _ fun t => ?_) (strict_of _ _ (-5 / 12) ?_)
  · have a0 := min_le_left (u0 (2 / 3)) t; have b0 := min_le_right (u0 (2 / 3)) t
    have a1 := min_le_left (u1 (2 / 3)) t; have b1 := min_le_right (u1 (2 / 3)) t
    have a2 := min_le_left (u2 (2 / 3)) t; have b2 := min_le_right (u2 (2 / 3)) t
    have a3 := min_le_left (u3 (2 / 3)) t; have b3 := min_le_right (u3 (2 / 3)) t
    rcases min_cases (u0 (1 / 2)) t with ⟨c0, d0⟩ | ⟨c0, d0⟩ <;>
    rcases min_cases (u1 (1 / 2)) t with ⟨c1, d1⟩ | ⟨c1, d1⟩ <;>
    rcases min_cases (u2 (1 / 2)) t with ⟨c2, d2⟩ | ⟨c2, d2⟩ <;>
    rcases min_cases (u3 (1 / 2)) t with ⟨c3, d3⟩ | ⟨c3, d3⟩ <;>
    linarith
  · have a0 := min_le_left (u0 (2 / 3)) (-5 / 12); have b0 := min_le_right (u0 (2 / 3)) (-5 / 12)
    have a1 := min_le_left (u1 (2 / 3)) (-5 / 12); have b1 := min_le_right (u1 (2 / 3)) (-5 / 12)
    have a2 := min_le_left (u2 (2 / 3)) (-5 / 12); have b2 := min_le_right (u2 (2 / 3)) (-5 / 12)
    have a3 := min_le_left (u3 (2 / 3)) (-5 / 12); have b3 := min_le_right (u3 (2 / 3)) (-5 / 12)
    rcases min_cases (u0 (1 / 2)) (-5 / 12) with ⟨c0, d0⟩ | ⟨c0, d0⟩ <;>
    rcases min_cases (u1 (1 / 2)) (-5 / 12) with ⟨c1, d1⟩ | ⟨c1, d1⟩ <;>
    rcases min_cases (u2 (1 / 2)) (-5 / 12) with ⟨c2, d2⟩ | ⟨c2, d2⟩ <;>
    rcases min_cases (u3 (1 / 2)) (-5 / 12) with ⟨c3, d3⟩ | ⟨c3, d3⟩ <;>
    linarith

theorem mixed_two_thirds_not_justified : ¬ mixed.Justified {()} (draw (2 / 3)) := fun h =>
  h.2 _ (draw_mem (by norm_num) (by norm_num)) mixed_half_beats_two_thirds

end Mixed

section Payer

def payer : Data (Fin 3) Unit Empty (fun _ => Fin 3) where
  a := fun _ => ![1 / 5, 4 / 5, 1]
  X := fun _ => ![![2, 8, 7], ![8, 8, 7], ![1, 0, 1]]
  R := fun r => r.elim

def pure (j : Fin 3) : Fin 3 → ℝ := Pi.single j 1

theorem cap_pure (j : Fin 3) (t : ℝ) :
    payer.cap () (pure j) t = 1 / 5 * min (payer.X () 0 j) t + 4 / 5 * min (payer.X () 1 j) t +
      min (payer.X () 2 j) t := by
  simp only [Data.cap, Data.x, Fin.sum_univ_three, pure]
  fin_cases j <;> simp [payer]

theorem r1_util : payer.cap () (pure 0) 8 = 39 / 5 ∧ payer.cap () (pure 1) 8 = 8 := by
  rw [cap_pure, cap_pure]; norm_num [payer, min_def]

theorem r1_cap1 : payer.cap () (pure 0) 1 = 2 ∧ payer.cap () (pure 1) 1 = 1 := by
  rw [cap_pure, cap_pure]; norm_num [payer, min_def]

theorem r1_neither : ¬ payer.Weak () (pure 1) (pure 0) ∧ ¬ payer.Weak () (pure 0) (pure 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h 1; rw [r1_cap1.1, r1_cap1.2] at this; norm_num at this
  · have := h 8; rw [r1_util.1, r1_util.2] at this; norm_num at this

theorem cap_U (t : ℝ) : payer.cap () (pure 0) t = 1 / 5 * min 2 t + 4 / 5 * min 8 t + min 1 t := by
  rw [cap_pure]; simp [payer]

theorem cap_A (t : ℝ) : payer.cap () (pure 2) t = 1 / 5 * min 7 t + 4 / 5 * min 7 t + min 1 t := by
  rw [cap_pure]; simp [payer]

theorem r1_A_beats : payer.Beats {()} (pure 2) (pure 0) := by
  refine ⟨fun m _ t => ?_, (), mem_singleton_self _, 8, ?_⟩
  · cases m
    rw [cap_U, cap_A]
    rcases min_cases (2 : ℝ) t with ⟨c0, d0⟩ | ⟨c0, d0⟩ <;>
    rcases min_cases (8 : ℝ) t with ⟨c1, d1⟩ | ⟨c1, d1⟩ <;>
    rcases min_cases (7 : ℝ) t with ⟨c2, d2⟩ | ⟨c2, d2⟩ <;>
    linarith
  · rw [cap_U, cap_A]; norm_num [min_def]

end Payer

section NotNecessary

def two4 (a : Fin 4 → ℝ) (u v : Fin 4 → ℝ) : Data (Fin 2) Unit Empty (fun _ => Fin 4) where
  a := fun _ => a
  X := fun _ i => ![u i, v i]
  R := fun r => r.elim

theorem cap_two4 (a u v : Fin 4 → ℝ) (j : Fin 2) (t : ℝ) :
    (two4 a u v).cap () (Pi.single j 1) t = ∑ i, a i * min (![u i, v i] j) t := by
  simp only [Data.cap, Data.x, two4, Fin.sum_univ_two]
  fin_cases j <;> simp

def ex1 : Data (Fin 2) Unit Empty (fun _ => Fin 4) :=
  two4 ![1 / 6, 1 / 6, 4 / 6, 1] ![0, 0, 7, 6] ![7, 0, 7, 5]

theorem r2_beats : ex1.Beats {()} (Pi.single 1 1) (Pi.single 0 1) ∧ ¬ ((0 : ℝ) + 7 ≤ 6 + 0) := by
  refine ⟨⟨fun m _ t => ?_, (), mem_singleton_self _, 7, ?_⟩, by norm_num⟩
  · cases m
    simp only [ex1, cap_two4, Fin.sum_univ_four]
    simp
    rcases min_cases (0 : ℝ) t with ⟨c0, d0⟩ | ⟨c0, d0⟩ <;>
    rcases min_cases (7 : ℝ) t with ⟨c1, d1⟩ | ⟨c1, d1⟩ <;>
    rcases min_cases (6 : ℝ) t with ⟨c2, d2⟩ | ⟨c2, d2⟩ <;>
    rcases min_cases (5 : ℝ) t with ⟨c3, d3⟩ | ⟨c3, d3⟩ <;>
    linarith
  · simp only [ex1, cap_two4, Fin.sum_univ_four]
    norm_num [min_def]

def ex2 : Data (Fin 2) Unit Empty (fun _ => Fin 4) :=
  two4 ![1 / 6, 1 / 6, 4 / 6, 0] ![0, 5, 10, 0] ![9, 4, 9, 0]

theorem r2_failed_beats : ex2.Beats {()} (Pi.single 1 1) (Pi.single 0 1) := by
  refine ⟨fun m _ t => ?_, (), mem_singleton_self _, 10, ?_⟩
  · cases m
    simp only [ex2, cap_two4, Fin.sum_univ_four]
    simp
    rcases min_cases (0 : ℝ) t with ⟨c0, d0⟩ | ⟨c0, d0⟩ <;>
    rcases min_cases (5 : ℝ) t with ⟨c1, d1⟩ | ⟨c1, d1⟩ <;>
    rcases min_cases (10 : ℝ) t with ⟨c2, d2⟩ | ⟨c2, d2⟩ <;>
    rcases min_cases (9 : ℝ) t with ⟨c3, d3⟩ | ⟨c3, d3⟩ <;>
    rcases min_cases (4 : ℝ) t with ⟨c4, d4⟩ | ⟨c4, d4⟩ <;>
    linarith
  · simp only [ex2, cap_two4, Fin.sum_univ_four]
    norm_num [min_def]

end NotNecessary

section Office

def apgRows : Data (Fin 2) Unit Empty (fun _ => Fin 5) where
  a := fun _ => ![2, 1 / 6, 1 / 6, 4 / 6, 2]
  X := fun _ => ![![3, 3], ![3, 5], ![3, 3], ![5, 5], ![3, 23 / 8]]
  R := fun r => r.elim

theorem cap_apg (j : Fin 2) (t : ℝ) :
    apgRows.cap () (Pi.single j 1) t = 2 * min (apgRows.X () 0 j) t + 1 / 6 * min (apgRows.X () 1 j) t +
      1 / 6 * min (apgRows.X () 2 j) t + 4 / 6 * min (apgRows.X () 3 j) t + 2 * min (apgRows.X () 4 j) t := by
  simp only [Data.cap, Data.x, Fin.sum_univ_five, Fin.sum_univ_two]
  fin_cases j <;> simp [apgRows]

theorem r3_apg_cap3 : apgRows.cap () (Pi.single 0 1) 3 = 15 ∧ apgRows.cap () (Pi.single 1 1) 3 = 59 / 4 := by
  rw [cap_apg, cap_apg]; norm_num [apgRows, min_def]

theorem r3_not_weak : ¬ apgRows.Weak () (Pi.single 1 1) (Pi.single 0 1) ∧
    apgRows.cap () (Pi.single 0 1) 6 < apgRows.cap () (Pi.single 1 1) 6 := by
  refine ⟨fun h => ?_, ?_⟩
  · have := h 3; rw [r3_apg_cap3.1, r3_apg_cap3.2] at this; norm_num at this
  · rw [cap_apg, cap_apg]; norm_num [apgRows, min_def]

theorem r3_menu_bound (w : Fin 5 → ℝ) (hw : ∑ i, w i = 3 + 3 + 3 + 6 - 1 / 4) :
    ∑ i, min (w i) 3 ≤ 59 / 4 ∧ (59 / 4 : ℝ) < 15 := by
  refine ⟨?_, by norm_num⟩
  calc ∑ i, min (w i) 3 ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => min_le_left _ _
    _ = 59 / 4 := by rw [hw]; norm_num

end Office

section Support

open Contract ChecksOrder CheckFundingAPG

variable {W : World} {C : Contract W} {l l' : C.Law} {cap : W.Being → Prop}

def Cell (C : Contract W) (cap : W.Being → Prop) (b : W.Being) (s x : C.State) : Prop :=
  (cap b → C.conduct x = C.conduct s) ∧ (¬ cap b → x = s)

theorem cell_self (b : W.Being) (s : C.State) : Cell C cap b s s := ⟨fun _ => rfl, fun _ => rfl⟩

def StopsByConduct (R : EventRemedy C l l') : Prop :=
  ∀ s s', C.conduct s = C.conduct s' → (R.stops s ↔ R.stops s')

def ChargeByConduct (cap : W.Being → Prop) (R : EventRemedy C l l') : Prop :=
  ∀ b, cap b → ∀ s s', C.conduct s = C.conduct s' → 0 < R.cost s b → 0 < R.cost s' b

theorem apg_mono {w v : C.State → W.Being → ℝ} {s : C.State} {b : W.Being}
    (h : ∀ x, Cell C cap b s x → w x b ≤ v x b) : C.apgProfile cap w s b ≤ C.apgProfile cap v s b := by
  simp only [Contract.apgProfile]
  by_cases hb : cap b
  · rw [ite_eq_left hb, ite_eq_left hb]
    exact conductPart_le fun x hx => h x ⟨fun _ => hx, fun hn => absurd hb hn⟩
  · rw [ite_eq_right hb, ite_eq_right hb]
    exact h s (cell_self b s)

theorem apg_cross {w v : C.State → W.Being → ℝ} {s s' : C.State} {b b' : W.Being}
    (h : ∀ x, Cell C cap b s x → ∀ y, Cell C cap b' s' y → w x b ≤ v y b') :
    C.apgProfile cap w s b ≤ C.apgProfile cap v s' b' := by
  have key : ∀ y, Cell C cap b' s' y → C.apgProfile cap w s b ≤ v y b' := by
    intro y hy
    have := apg_mono (cap := cap) (s := s) (b := b) (w := w) (v := fun _ _ => v y b') fun x hx => h x hx y hy
    simp only [Contract.apgProfile] at this ⊢
    by_cases hb : cap b
    · rw [ite_eq_left hb, ite_eq_left hb] at this
      rw [ite_eq_left hb]
      rwa [conductPart_of_const (w := fun _ _ => v y b') (fun _ _ _ => rfl)] at this
    · rw [ite_eq_right hb, ite_eq_right hb] at this
      rw [ite_eq_right hb]
      exact this
  conv_rhs => simp only [Contract.apgProfile]
  by_cases hb' : cap b'
  · rw [ite_eq_left hb']
    have h2 := conductPart_le (C := C) (w := fun _ _ => C.apgProfile cap w s b) (w' := v) (a := b') (a' := b')
      (s := s') fun y hy => key y ⟨fun _ => hy, fun hn => absurd hb' hn⟩
    rwa [conductPart_of_const (w := fun _ _ => C.apgProfile cap w s b) (fun _ _ _ => rfl)] at h2
  · rw [ite_eq_right hb']
    exact key s' (cell_self b' s')

theorem prevented_cell (R : EventRemedy C l l') (hstop : StopsByConduct R) {b : W.Being} {s x : C.State}
    (hx : Cell C cap b s x) : R.prevented x b = R.prevented s b := by
  by_cases hb : cap b
  · have e := hstop x s (hx.1 hb)
    unfold EventRemedy.prevented
    by_cases h1 : R.stops x
    · rw [ite_eq_left h1, ite_eq_left (e.1 h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (e.2 h))]
  · rw [hx.2 hb]

theorem progressiveAPG_of_support (R : EventRemedy C l l') (hp : R.Progressive) (hstop : StopsByConduct R)
    (hsupp : ChargeByConduct cap R) : ProgressiveAPG C cap l l' := by
  intro s b s' b' hi hj

  have hpi : 0 < R.prevented s b := by
    by_contra hn
    have h0 : R.prevented s b = 0 := le_antisymm (not_lt.1 hn) (R.prevented_nonneg s b)
    have : C.apgProfile cap (C.welfare l') s b ≤ C.apgProfile cap (C.welfare l) s b :=
      apg_mono fun x hx => by
        rw [R.welfare_eq' x b, prevented_cell R hstop hx, h0]
        linarith [R.cost_nonneg x b]
    linarith
  have hpx : ∀ x, Cell C cap b s x → 0 < R.prevented x b := fun x hx => by
    rw [prevented_cell R hstop hx]; exact hpi

  have hcy0 : ∃ y, Cell C cap b' s' y ∧ 0 < R.cost y b' := by
    by_contra hn
    push Not at hn
    have : C.apgProfile cap (C.welfare l) s' b' ≤ C.apgProfile cap (C.welfare l') s' b' :=
      apg_mono fun y hy => by
        rw [R.welfare_eq' y b', le_antisymm (hn y hy) (R.cost_nonneg y b')]
        linarith [R.prevented_nonneg y b']
    linarith
  obtain ⟨y0, hy0, hc0⟩ := hcy0
  have hcy : ∀ y, Cell C cap b' s' y → 0 < R.cost y b' := by
    intro y hy
    by_cases hb' : cap b'
    · exact hsupp b' hb' y0 y ((hy0.1 hb').trans (hy.1 hb').symm) hc0
    · rw [hy.2 hb', ← hy0.2 hb']; exact hc0

  have hpj : R.prevented s' b' = 0 := by
    by_contra hn
    have hpos : 0 < R.prevented s' b' := lt_of_le_of_ne (R.prevented_nonneg s' b') (Ne.symm hn)
    have : C.apgProfile cap (C.welfare l) s' b' ≤ C.apgProfile cap (C.welfare l') s' b' :=
      apg_mono fun y hy =>
        (hp y b' y b' (by rw [prevented_cell R hstop hy]; exact hpos) (hcy y hy)).1
    linarith

  refine ⟨apg_cross fun x hx y hy => (hp x b y b' (hpx x hx) (hcy y hy)).1, apg_cross fun x hx y hy => ?_⟩
  have h2 := (hp x b y b' (hpx x hx) (hcy y hy)).2
  have e1 : R.prevented y b' = 0 := by rw [prevented_cell R hstop hy, hpj]
  rw [R.welfare_eq' x b]
  linarith [R.cost_nonneg x b]

theorem unchecked_not_justifiedAPG_of_support (R : EventRemedy C l l') (hf : l' ∈ C.feasible)
    (hp : R.Progressive) (hw : R.Worth) (hstop : StopsByConduct R) (hsupp : ChargeByConduct cap R) :
    ¬ C.JustifiedAPG cap l :=
  unchecked_not_justifiedAPG_of_progressiveAPG R hf (progressiveAPG_of_support R hp hstop hsupp) hw

theorem unchecked_not_keptAPG_of_support (R : EventRemedy C l l') (hf : l' ∈ C.feasible)
    (hp : R.Progressive) (hw : R.Worth) (hstop : StopsByConduct R) (hsupp : ChargeByConduct cap R)
    {S : Set C.Law} (hS : ∀ m ∈ S, C.JustifiedAPG cap m) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    l ∉ OrderOfDecision C A S compt lift t :=
  unchecked_not_keptAPG_of_progressiveAPG R hf (progressiveAPG_of_support R hp hstop hsupp) hw hS A compt lift t

end Support

end Lex.MixedOddsChecks
