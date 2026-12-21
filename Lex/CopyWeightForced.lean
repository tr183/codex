import Mathlib

namespace Lex.CopyWeightForced

def Chooser (φ : ℝ → ℝ) : Prop := Monotone φ ∧ ConcaveOn ℝ Set.univ φ

theorem chooser_id : Chooser id := ⟨monotone_id, concaveOn_id convex_univ⟩

def valX (wA wB a b : ℝ) (φ : ℝ → ℝ) : ℝ := wA * φ a + wB * φ (-b)

def valY (wA wB : ℝ) (φ : ℝ → ℝ) : ℝ := (wA + wB) * φ 0

def YSup (wA wB a b : ℝ) : Prop :=
  (∀ φ, Chooser φ → valX wA wB a b φ ≤ valY wA wB φ) ∧ ∃ φ, Chooser φ ∧ valX wA wB a b φ < valY wA wB φ

theorem conc_ineq {φ : ℝ → ℝ} (hφ : Chooser φ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * (φ a - φ 0) ≤ a * (φ 0 - φ (-b)) := by
  have hab : 0 < a + b := by linarith
  have h := hφ.2.2 (Set.mem_univ (-b)) (Set.mem_univ a) (div_nonneg ha.le hab.le) (div_nonneg hb.le hab.le)
    (by rw [← add_div, div_self hab.ne'])
  have e : (a / (a + b)) • (-b) + (b / (a + b)) • a = (0 : ℝ) := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at h
  simp only [smul_eq_mul] at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hab] at h
  nlinarith [h]

theorem ysup_of_lt {wA wB a b : ℝ} (hA : 0 ≤ wA) (ha : 0 < a) (hb : 0 < b) (h : wA * a < wB * b) :
    YSup wA wB a b := by
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · unfold valX valY
    have c := conc_ineq hφ ha hb
    have hm : φ (-b) ≤ φ 0 := hφ.1 (by linarith)
    have h1 : wA * (b * (φ a - φ 0)) ≤ wA * (a * (φ 0 - φ (-b))) := mul_le_mul_of_nonneg_left c hA
    have h2 : 0 ≤ (wB * b - wA * a) * (φ 0 - φ (-b)) := mul_nonneg (by linarith) (by linarith)
    have key : 0 ≤ b * ((wA + wB) * φ 0 - (wA * φ a + wB * φ (-b))) := by nlinarith [h1, h2]
    exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left hb).1 key)
  · simp only [valX, valY, id]
    linarith

theorem not_ysup_of_gt {wA wB a b : ℝ} (h : wB * b < wA * a) : ¬ YSup wA wB a b := fun ⟨hw, _⟩ => by
  have := hw id chooser_id
  simp only [valX, valY, id] at this
  linarith

theorem copy_weight_forced (ω : ℕ → ℝ) (hpos : ∀ k, 0 < ω k)
    (hinv : ∀ k : ℕ, 0 < k → ∀ a b : ℝ, 0 < a → 0 < b →
      (YSup ((k : ℝ) * ω k) (ω 1) a b ↔ YSup (ω 1) (ω 1) a b))
    {k : ℕ} (hk : 0 < k) : (k : ℝ) * ω k = ω 1 := by
  have h1 := hpos 1
  have hkω : 0 < (k : ℝ) * ω k := mul_pos (by exact_mod_cast hk) (hpos k)
  set b : ℝ := ((k : ℝ) * ω k + ω 1) / (2 * ω 1) with hbdef
  have hbpos : 0 < b := by rw [hbdef]; positivity
  have hωb : ω 1 * b = ((k : ℝ) * ω k + ω 1) / 2 := by rw [hbdef]; field_simp
  rcases lt_trichotomy ((k : ℝ) * ω k) (ω 1) with hlt | heq | hgt
  · exfalso
    have hX : YSup ((k : ℝ) * ω k) (ω 1) 1 b :=
      ysup_of_lt hkω.le one_pos hbpos (by rw [hωb, mul_one]; linarith)
    have hR : ¬ YSup (ω 1) (ω 1) 1 b := not_ysup_of_gt (by rw [hωb, mul_one]; linarith)
    exact hR ((hinv k hk 1 b one_pos hbpos).1 hX)
  · exact heq
  · exfalso
    have hX : ¬ YSup ((k : ℝ) * ω k) (ω 1) 1 b := not_ysup_of_gt (by rw [hωb, mul_one]; linarith)
    have hR : YSup (ω 1) (ω 1) 1 b := ysup_of_lt h1.le one_pos hbpos (by rw [hωb, mul_one]; linarith)
    exact hX ((hinv k hk 1 b one_pos hbpos).2 hR)

theorem copy_weight_eq_share (ω : ℕ → ℝ) (hpos : ∀ k, 0 < ω k)
    (hinv : ∀ k : ℕ, 0 < k → ∀ a b : ℝ, 0 < a → 0 < b →
      (YSup ((k : ℝ) * ω k) (ω 1) a b ↔ YSup (ω 1) (ω 1) a b))
    {k : ℕ} (hk : 0 < k) : ω k = ω 1 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← copy_weight_forced ω hpos hinv hk]
  field_simp

theorem invariant_of_split (ω : ℕ → ℝ) (h : ∀ k : ℕ, 0 < k → (k : ℝ) * ω k = ω 1) :
    ∀ k : ℕ, 0 < k → ∀ a b : ℝ, 0 < a → 0 < b →
      (YSup ((k : ℝ) * ω k) (ω 1) a b ↔ YSup (ω 1) (ω 1) a b) := by
  intro k hk a b _ _
  rw [h k hk]

theorem full_count_not_invariant (w : ℝ) (hw : 0 < w) :
    YSup w w 1 (3 / 2) ∧ ¬ YSup ((2 : ℕ) * w) w 1 (3 / 2) := by
  refine ⟨ysup_of_lt hw.le one_pos (by norm_num) (by nlinarith), not_ysup_of_gt ?_⟩
  push_cast
  nlinarith

end Lex.CopyWeightForced
