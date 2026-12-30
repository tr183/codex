import Lex.CoreOD
import Lex.ReviewInformation
import Lex.FiniteLots

namespace Lex.MenuReturns

open MinCascade ReviewInformation

noncomputable def val (φ : ℝ → ℝ) (p : ℚ × ℚ × ℚ) : ℝ := (p.1 + p.2.2) * (φ 2 + φ 7) + p.2.1 * (φ 4 + φ 4)

noncomputable def valM (φ : ℝ → ℝ) (p : ℚ × ℚ × ℚ) : ℝ := φ ((p.1 + p.2.2) * 2 + p.2.1 * 4) + φ ((p.1 + p.2.2) * 7 + p.2.1 * 4)

def Weakly (v : (ℝ → ℝ) → ℚ × ℚ × ℚ → ℝ) (p q : ℚ × ℚ × ℚ) : Prop := ∀ φ, Chooser φ → v φ q ≤ v φ p

def Superior (v : (ℝ → ℝ) → ℚ × ℚ × ℚ → ℝ) (p q : ℚ × ℚ × ℚ) : Prop := Weakly v p q ∧ ∃ φ, Chooser φ ∧ v φ q < v φ p

variable {p q : ℚ × ℚ × ℚ}

theorem cast_lot (h : Lot p) : (0 : ℝ) ≤ p.1 ∧ (0 : ℝ) ≤ p.2.1 ∧ (0 : ℝ) ≤ p.2.2 ∧ (p.1 : ℝ) + p.2.1 + p.2.2 = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩

theorem same_Y (hp : Lot p) (hq : Lot q) (h : Weakly val p q ∨ Weakly valM p q) : (p.2.1 : ℝ) = q.2.1 := by
  obtain ⟨a1, a2, a3, a4⟩ := cast_lot hp
  obtain ⟨b1, b2, b3, b4⟩ := cast_lot hq
  rcases h with h | h
  · have h1 := h id chooser_id
    have h2 := h _ (chooser_min 4)
    simp only [val, id, min_self, min_eq_left (by norm_num : (2 : ℝ) ≤ 4), min_eq_right (by norm_num : (4 : ℝ) ≤ 7)] at h1 h2
    nlinarith
  · have h1 := h id chooser_id
    have h2 := h _ (chooser_min 4)
    simp only [valM, id] at h1 h2
    rw [min_eq_left (by nlinarith), min_eq_right (by nlinarith), min_eq_left (by nlinarith), min_eq_right (by nlinarith)] at h2
    nlinarith

theorem none_superior (hp : Lot p) (hq : Lot q) : ¬ Superior val p q ∧ ¬ Superior valM p q := by
  obtain ⟨_, _, _, a4⟩ := cast_lot hp
  obtain ⟨_, _, _, b4⟩ := cast_lot hq
  constructor <;> rintro ⟨h, φ, _, hs⟩
  · have e := same_Y hp hq (Or.inl h)
    refine hs.ne ?_
    simp only [val]; rw [e, show (p.1 : ℝ) + p.2.2 = q.1 + q.2.2 by linarith]
  · have e := same_Y hp hq (Or.inr h)
    refine hs.ne ?_
    simp only [valM]; rw [e, show (p.1 : ℝ) + p.2.2 = q.1 + q.2.2 by linarith]

def Suffering (v : (ℝ → ℝ) → ℚ × ℚ × ℚ → ℝ) (S : Set (ℚ × ℚ × ℚ)) (p : ℚ × ℚ × ℚ) : Prop := ∀ q ∈ S, BeatsS q p → Weakly v p q

def tests (v : (ℝ → ℝ) → ℚ × ℚ × ℚ → ℝ) (t : ℚ) (S : Set (ℚ × ℚ × ℚ)) : List (ℚ × ℚ × ℚ → Prop) := [Suffering v S, fun _ => True, fun _ => True, MeetsFloor1 t]

def kept (v : (ℝ → ℝ) → ℚ × ℚ × ℚ → ℝ) (t : ℚ) (S : Set (ℚ × ℚ × ℚ)) : Set (ℚ × ℚ × ℚ) := undom (tests v t S) S

def two : Set (ℚ × ℚ × ℚ) := {p | Lot p ∧ p.2.2 = 0}

def three : Set (ℚ × ℚ × ℚ) := {p | Lot p}

theorem lotX : Lot (1, 0, 0) := by unfold Lot; norm_num
theorem lotY : Lot (0, 1, 0) := by unfold Lot; norm_num
theorem lotZ : Lot (0, 0, 1) := by unfold Lot; norm_num

variable {t : ℚ} (h2 : 2 < t) (h4 : t ≤ 4)
include h2 h4

theorem floor_iff (h : Lot p) : MeetsFloor1 t p ↔ p = (0, 1, 0) := floor_only_Y_iff h2 h4 p h

variable (v : (ℝ → ℝ) → ℚ × ℚ × ℚ → ℝ)

theorem kept_two : kept v t two = {(0, 1, 0)} := by
  have hY : ((0, 1, 0) : ℚ × ℚ × ℚ) ∈ two := ⟨lotY, rfl⟩
  have hsuff : Suffering v two (0, 1, 0) := by
    rintro ⟨x, y, z⟩ ⟨hl, hz⟩ hb
    obtain rfl : z = 0 := hz
    exact absurd hb (suffY_two x y hl)
  have hpass : ∀ P ∈ tests v t two, P (0, 1, 0) := by
    intro P hP
    simp only [tests, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact hsuff
    · trivial
    · trivial
    · exact (floor_iff h2 h4 lotY).2 rfl
  ext p
  constructor
  · rintro ⟨hp, hd⟩
    by_contra hne
    exact hd _ hY ⟨fun P hP _ => hpass P hP, MeetsFloor1 t, by simp [tests], hpass _ (by simp [tests]), fun h => hne ((floor_iff h2 h4 hp.1).1 h)⟩
  · rintro rfl
    exact ⟨hY, fun q _ ⟨_, P, hP, _, hn⟩ => hn (hpass P hP)⟩

theorem X_returns (hv : v = val ∨ v = valM) : (1, 0, 0) ∈ kept v t three := by
  refine ⟨lotX, fun q hq ⟨h1, P, hP, hPq, hn⟩ => ?_⟩
  have hs : Suffering v three (1, 0, 0) := fun q hq hb => absurd hb (suffX_three q hq)
  have hq1 : Suffering v three q := h1 _ (by simp [tests]) hs
  simp only [tests, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact hn hs
  · exact hn trivial
  · exact hn trivial
  · obtain rfl := (floor_iff h2 h4 hq).1 hPq
    have hw := hq1 _ lotZ Y_fails_three
    have := same_Y (p := (0, 1, 0)) (q := (0, 0, 1)) lotY lotZ (by rcases hv with rfl | rfl <;> [exact Or.inl hw; exact Or.inr hw])
    norm_num at this

theorem Y_stays : (0, 1, 0) ∈ kept v t three := by
  refine ⟨lotY, fun q hq ⟨h1, P, hP, hPq, hn⟩ => ?_⟩
  have : MeetsFloor1 t q := h1 _ (by simp [tests]) ((floor_iff h2 h4 lotY).2 rfl)
  obtain rfl := (floor_iff h2 h4 hq).1 this
  exact hn hPq

end Lex.MenuReturns
