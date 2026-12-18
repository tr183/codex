import Mathlib

namespace Lex.RegimeDraws

def Chooser (φ : ℝ → ℝ) : Prop := Monotone φ ∧ ConcaveOn ℝ Set.univ φ

theorem chooser_id : Chooser id := ⟨monotone_id, concaveOn_id convex_univ⟩

theorem chooser_min (c : ℝ) : Chooser fun z => min z c := by
  refine ⟨fun a b h => min_le_min_right c h, ?_⟩
  exact (concaveOn_id convex_univ).inf (concaveOn_const c convex_univ)

theorem mix_third {φ : ℝ → ℝ} (h : Chooser φ) (a b : ℝ) :
    (1 / 3) * φ a + (2 / 3) * φ b ≤ φ ((1 / 3) * a + (2 / 3) * b) := by
  have := h.2.2 (Set.mem_univ a) (Set.mem_univ b) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  simpa [smul_eq_mul] using this

def sideA (φ : ℝ → ℝ) (d : ℝ) : ℝ := φ (-5) + 3 * φ d

def sideB (φ : ℝ → ℝ) (d : ℝ) : ℝ := φ 0 + 3 * φ (d - 2)

theorem util_prefers_A (d : ℝ) : sideB id d < sideA id d := by
  simp only [sideA, sideB, id]; linarith

theorem split_of_gt {d : ℝ} (hd : -3 < d) :
    sideA (fun z => min z (d - 2)) d < sideB (fun z => min z (d - 2)) d := by
  simp only [sideA, sideB]
  rw [min_eq_left (show (-5 : ℝ) ≤ d - 2 by linarith), min_eq_right (show d - 2 ≤ d by linarith), min_self]
  have : (-5 : ℝ) < min 0 (d - 2) := lt_min (by norm_num) (by linarith)
  linarith

theorem cross_neg {a b c e : ℝ} (hb : b < 0) (he : e < 0) (h : a / b ≤ c / e) : a * e ≤ c * b := by
  rw [← neg_div_neg_eq a b, ← neg_div_neg_eq c e, div_le_div_iff₀ (by linarith) (by linarith)] at h
  linarith

theorem chord {φ : ℝ → ℝ} (h : Chooser φ) {d : ℝ} (hd : d ≤ -3) :
    φ 0 - φ (-5) ≤ 3 * (φ d - φ (d - 2)) := by
  have hc : ConvexOn ℝ Set.univ (fun z => -φ z) := h.2.neg
  have s1 := hc.secant_mono (Set.mem_univ (d - 2)) (Set.mem_univ d) (Set.mem_univ 0)
    (ne_of_gt (by linarith)) (ne_of_gt (by linarith)) (by linarith)
  have s2 := hc.secant_mono (Set.mem_univ (0 : ℝ)) (Set.mem_univ (d - 2)) (Set.mem_univ (-5))
    (ne_of_lt (by linarith)) (by norm_num) (by linarith)
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at s1
  have s2' := cross_neg (by linarith) (by norm_num) s2
  have hm : φ (-5) ≤ φ 0 := h.1 (by norm_num)
  have hp : (0 : ℝ) < 2 - d := by linarith
  have h3 : 0 ≤ (5 * (φ d - φ (d - 2)) - 2 * (φ 0 - φ (-5))) * (2 - d) := by nlinarith
  have h4 := (mul_nonneg_iff_of_pos_right hp).1 h3
  linarith

theorem A_preferred_of_le {φ : ℝ → ℝ} (h : Chooser φ) {d : ℝ} (hd : d ≤ -3) : sideB φ d ≤ sideA φ d := by
  have := chord h hd
  simp only [sideA, sideB]; linarith

theorem A_preferred_at_threshold {φ : ℝ → ℝ} (h : Chooser φ) : sideB φ (-3) ≤ sideA φ (-3) :=
  A_preferred_of_le h le_rfl

def fineTen (φ : ℝ → ℝ) : ℝ := φ 90 + 2 * φ 55

def fineSixty (φ : ℝ → ℝ) : ℝ := φ 40 + 2 * φ 80

noncomputable def fineLevel (φ : ℝ → ℝ) : ℝ := 3 * φ (200 / 3)

theorem positions_level : (100 : ℝ) - 100 / 3 = 200 / 3 ∧ (100 : ℝ) - (100 - 100 / 3) / 2 = 200 / 3 := by
  constructor <;> norm_num

theorem level_beats_ten {φ : ℝ → ℝ} (h : Chooser φ) : fineTen φ ≤ fineLevel φ := by
  have := mix_third h 90 55
  rw [show (1 / 3 : ℝ) * 90 + 2 / 3 * 55 = 200 / 3 by norm_num] at this
  simp only [fineTen, fineLevel]; linarith

theorem level_beats_sixty {φ : ℝ → ℝ} (h : Chooser φ) : fineSixty φ ≤ fineLevel φ := by
  have := mix_third h 40 80
  rw [show (1 / 3 : ℝ) * 40 + 2 / 3 * 80 = 200 / 3 by norm_num] at this
  simp only [fineSixty, fineLevel]; linarith

theorem level_strict_ten : fineTen (fun z => min z (200 / 3)) < fineLevel (fun z => min z (200 / 3)) := by
  simp only [fineTen, fineLevel]; norm_num [min_def]

theorem level_strict_sixty : fineSixty (fun z => min z (200 / 3)) < fineLevel (fun z => min z (200 / 3)) := by
  simp only [fineSixty, fineLevel]; norm_num [min_def]

noncomputable def accessConduct (φ : ℝ → ℝ) : ℝ := (1 / 2) * (φ (-2) + φ 0) + (1 / 2) * (φ (-2) + φ 0)

noncomputable def offenceConduct (φ : ℝ → ℝ) : ℝ := (1 / 2) * (φ 0 + φ (-3)) + (1 / 2) * (φ 0 + φ 0)

def accessNature (φ : ℝ → ℝ) : ℝ := φ (-2) + φ 0

noncomputable def offenceNature (φ : ℝ → ℝ) : ℝ := φ 0 + φ (-3 / 2)

theorem conduct_split :
    accessConduct id < offenceConduct id ∧
      offenceConduct (fun z => min z (-2)) < accessConduct (fun z => min z (-2)) := by
  constructor
  · simp only [accessConduct, offenceConduct, id]; norm_num
  · simp only [accessConduct, offenceConduct]; norm_num [min_def]

theorem nature_offence {φ : ℝ → ℝ} (h : Chooser φ) :
    accessNature φ ≤ offenceNature φ ∧ accessNature id < offenceNature id := by
  refine ⟨?_, by simp only [accessNature, offenceNature, id]; norm_num⟩
  have := h.1 (show (-2 : ℝ) ≤ -3 / 2 by norm_num)
  simp only [accessNature, offenceNature]; linarith

end Lex.RegimeDraws
