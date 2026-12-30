import Lex.ReviewInformation
import Lex.ReviewGuarantee
import Lex.ConcessionAssurance
import Lex.Axioms

namespace Lex.WorkedReviews

def sum7 (f : (Fin 7 → Bool) → ℕ) : ℕ :=
  let s := fun (h : Bool → ℕ) => h false + h true
  s fun a => s fun b => s fun c => s fun d => s fun e => s fun x => s fun y => f ![a, b, c, d, e, x, y]

def all7 (v : Fin 7 → Bool) : ℕ := (v 0).toNat + (v 1).toNat + (v 2).toNat + (v 3).toNat + (v 4).toNat + (v 5).toNat + (v 6).toNat
def five (v : Fin 7 → Bool) : ℕ := (v 0).toNat + (v 1).toNat + (v 2).toNat + (v 3).toNat + (v 4).toNat

def weight (v : Fin 7 → Bool) : ℕ := 3 ^ all7 v

def shown (stop : ℕ → Bool) (v : Fin 7 → Bool) : Bool × Bool := (stop (five v), decide (4 ≤ all7 v))

def seen (stop : ℕ → Bool) (r : Bool × Bool) : ℕ := sum7 fun v => if shown stop v = r then weight v else 0
def agreed (stop : ℕ → Bool) (r : Bool × Bool) (i : Fin 7) : ℕ := sum7 fun v => if shown stop v = r ∧ v i = r.2 then weight v else 0

def four (k : ℕ) : Bool := k == 1 || k == 4
def fourOrFive (k : ℕ) : Bool := k == 0 || k == 1 || k == 4 || k == 5

theorem stop_at_four : (∀ s d : Bool, ∀ i : Fin 7, (s = true → i.val < 5) →
    251 * seen four (s, d) ≤ 458 * agreed four (s, d) i ∧ 5 * agreed four (s, d) i ≤ 4 * seen four (s, d)) ∧
    251 * seen four (false, false) = 458 * agreed four (false, false) 0 ∧ 5 * agreed four (true, true) 0 = 4 * seen four (true, true) := by
  decide +kernel

theorem stop_at_five_too : (∀ s d : Bool, ∀ i : Fin 7, (s = true → i.val < 5) →
    27 * seen fourOrFive (s, d) ≤ 50 * agreed fourOrFive (s, d) i ∧ 8 * agreed fourOrFive (s, d) i ≤ 7 * seen fourOrFive (s, d)) ∧
    27 * seen fourOrFive (false, false) = 50 * agreed fourOrFive (false, false) 0 ∧ 8 * agreed fourOrFive (true, true) 0 = 7 * seen fourOrFive (true, true) := by
  decide +kernel

open ReviewInformation

noncomputable def worth (φ : ℝ → ℝ) (p : ℚ × ℚ × ℚ) : ℝ := (p.1 : ℝ) * (φ 2 + φ 7) + p.2.1 * (φ 4 + φ 4) + p.2.2 * (φ 2 + φ 7)

theorem all_lotteries_left {p r : ℚ × ℚ × ℚ} (hp : Lot p) (hr : Lot r) (h : ∀ φ, Chooser φ → worth φ p ≤ worth φ r) :
    ∀ φ, worth φ p = worth φ r := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨x', y', z'⟩ := r
  obtain ⟨-, -, -, h1⟩ := hp
  obtain ⟨-, -, -, h2⟩ := hr
  simp only at h1 h2
  have e1 : (x : ℝ) + y + z = 1 := by exact_mod_cast h1
  have e2 : (x' : ℝ) + y' + z' = 1 := by exact_mod_cast h2
  have a := h id chooser_id
  have b := h (fun t => min t 4) (chooser_min 4)
  simp only [worth, id] at a b
  norm_num at a b
  have hy : (y : ℝ) = y' := by linarith
  intro φ
  simp only [worth]
  have hx : (x : ℝ) = 1 - y - z := by linarith
  have hx' : (x' : ℝ) = 1 - y - z' := by linarith
  rw [hx, hx', hy]; ring

def Suff (S : Set (ℚ × ℚ × ℚ)) (p : ℚ × ℚ × ℚ) : Prop := ∀ r ∈ S, BeatsS r p → ∀ φ, Chooser φ → worth φ r ≤ worth φ p

theorem two_in_hand {t : ℚ} (h2 : 2 < t) (h4 : t ≤ 4) : MinCascade.undom [Suff {p | Lot p ∧ p.2.2 = 0}, MeetsFloor1 t] {p | Lot p ∧ p.2.2 = 0} = {(0, 1, 0)} := by
  have hY : (0, 1, 0) ∈ {p : ℚ × ℚ × ℚ | Lot p ∧ p.2.2 = 0} := ⟨by norm_num [Lot], rfl⟩
  have sY : Suff {p | Lot p ∧ p.2.2 = 0} (0, 1, 0) := by
    rintro ⟨x, y, z⟩ ⟨hr, hz⟩ hb
    simp only at hz
    subst hz
    exact absurd hb (suffY_two x y hr)
  have fY : MeetsFloor1 t (0, 1, 0) := (floor_only_Y_iff h2 h4 _ hY.1).2 rfl
  ext p
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hn⟩
    by_contra hne
    refine hn _ hY ⟨by simp [sY, fY], MeetsFloor1 t, by simp, fY, fun h => hne ((floor_only_Y_iff h2 h4 _ hp.1).1 h)⟩
  · rintro rfl
    refine ⟨hY, ?_⟩
    rintro r - ⟨-, P, hP, -, hn⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    exacts [hn sY, hn fY]

theorem three_in_hand {t : ℚ} (h2 : 2 < t) (h4 : t ≤ 4) : (1, 0, 0) ∈ MinCascade.undom [Suff {p | Lot p}, MeetsFloor1 t] {p | Lot p} ∧ ¬ Suff {p | Lot p} (0, 1, 0) := by
  have sX : Suff {p | Lot p} (1, 0, 0) := fun r hr hb => absurd hb (suffX_three r hr)
  have sY : ¬ Suff {p | Lot p} (0, 1, 0) := fun h => by
    have := h (0, 0, 1) (by norm_num [Lot]) Y_fails_three id chooser_id
    norm_num [worth] at this
  refine ⟨⟨by norm_num [Lot], ?_⟩, sY⟩
  rintro r hr ⟨h1, P, hP, h, hn⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl
  · exact hn sX
  · have := (floor_only_Y_iff h2 h4 r hr).1 h
    subst this
    exact sY (h1 _ (by simp) sX)

def left (K : ℚ) : ℚ := 96 / 5 - 2 / 5 * K

theorem evened_out (a b : ℚ) : left a + (a - b) / 5 = 96 / 5 - (a + b) / 5 ∧ left b - (a - b) / 5 = 96 / 5 - (a + b) / 5 := by
  unfold left; constructor <;> ring

theorem reserve_holds {S a b : ℚ} (hS : 11 ≤ S) (hab : a + b ≤ S) :
    17 ≤ left a + (a - b) / 5 + 4 / 5 * (S - 11) * (a + b - 9) / (4 * (S - 9)) ∧
      17 ≤ left b - (a - b) / 5 + 4 / 5 * (S - 11) * (a + b - 9) / (4 * (S - 9)) := by
  rw [(evened_out a b).1, (evened_out a b).2]
  exact ⟨ReviewGuarantee.transfer_floor S (a + b) hS hab, ReviewGuarantee.transfer_floor S (a + b) hS hab⟩

theorem not_evened_out : left 8 = 16 ∧ 4 / 5 * ((16 : ℚ) - 11) * (8 + 1 - 9) / (4 * (16 - 9)) = 0 := by norm_num [left]

theorem one_after_either {x y : ℝ}
    (hA : ∀ φ, Chooser φ → φ (4 - 1) + φ (1 / 2 * (2 / 5) + 1 / 2 * (4 / 5)) ≤ φ (4 - (1 / 2 * x + 1 / 2 * y)) + φ (1 / 2 * (2 / 5 * x) + 1 / 2 * (4 / 5 * y)))
    (hB : ∀ φ, Chooser φ → φ (4 - 1) + φ (1 / 5 * (1 / 2) + 4 / 5 * (3 / 5)) ≤ φ (4 - (1 / 5 * x + 4 / 5 * y)) + φ (1 / 5 * (1 / 2 * x) + 4 / 5 * (3 / 5 * y))) :
    x = 1 ∧ y = 1 := by
  have a1 := hA id chooser_id
  have b1 := hB id chooser_id
  have a2 := hA (fun t => min t (3 / 5)) (chooser_min _)
  simp only [id] at a1 b1
  have a3 : (3 : ℝ) / 5 ≤ 1 / 2 * (2 / 5 * x) + 1 / 2 * (4 / 5 * y) := by
    have h1 : min ((4 : ℝ) - 1) (3 / 5) = 3 / 5 := min_eq_right (by norm_num)
    have h2 : min (1 / 2 * (2 / 5) + 1 / 2 * (4 / 5) : ℝ) (3 / 5) = 3 / 5 := min_eq_right (by norm_num)
    simp only [h1, h2] at a2
    linarith [min_le_right (4 - (1 / 2 * x + 1 / 2 * y)) (3 / 5 : ℝ), min_le_left (1 / 2 * (2 / 5 * x) + 1 / 2 * (4 / 5 * y)) (3 / 5 : ℝ)]
  constructor <;> linarith

theorem one_after_either_floor : (2 : ℝ) / 5 ≤ 2 / 5 * 1 ∧ (2 : ℝ) / 5 ≤ 4 / 5 * 1 ∧ (2 : ℝ) / 5 ≤ 1 / 2 * 1 ∧ (2 : ℝ) / 5 ≤ 3 / 5 * 1 ∧ (2 : ℝ) / 5 < 4 / 5 ∧ (1 : ℝ) / 2 < 3 / 5 := by norm_num

open ConcessionAssurance

def unchecked (h a b : ℚ) : ℚ := (dd h - a * (29 / 6) - b * (19 / 4)) / (1 - a - b)

theorem pair_rival_fits {h₁ h₂ : ℚ} (a1 : 1 / 8 ≤ h₁) (b1 : h₁ ≤ 5 / 31) (a2 : 1 / 8 ≤ h₂) (b2 : h₂ ≤ 5 / 31) :
    qm h₁ * (29 / 6) + qm h₂ * (19 / 4) + (1 - qm h₁ - qm h₂) * unchecked h₁ (qm h₁) (qm h₂) = dd h₁ ∧
      qm h₂ * (29 / 6) + qm h₁ * (19 / 4) + (1 - qm h₂ - qm h₁) * unchecked h₂ (qm h₂) (qm h₁) = dd h₂ ∧
      4 ≤ unchecked h₁ (qm h₁) (qm h₂) ∧ 4 ≤ unchecked h₂ (qm h₂) (qm h₁) ∧
      2 + 3 / 2 * (unchecked h₁ (qm h₁) (qm h₂) + unchecked h₂ (qm h₂) (qm h₁)) + 6 ≤ 45 / 2 := by
  have r : 0 < 1 - qm h₁ - qm h₂ := by unfold qm; linarith
  have r' : 1 - qm h₂ - qm h₁ = 1 - qm h₁ - qm h₂ := by ring
  unfold unchecked
  rw [r']
  refine ⟨by rw [mul_div_cancel₀ _ r.ne']; ring, by rw [mul_div_cancel₀ _ r.ne']; ring, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ r]; unfold qm dd; linarith
  · rw [le_div_iff₀ r]; unfold qm dd; linarith
  · rw [← add_div]
    have : (dd h₁ - qm h₁ * (29 / 6) - qm h₂ * (19 / 4) + (dd h₂ - qm h₂ * (29 / 6) - qm h₁ * (19 / 4))) / (1 - qm h₁ - qm h₂) ≤ 29 / 3 := by
      rw [div_le_iff₀ r]; unfold qm dd; linarith
    linarith

end Lex.WorkedReviews
