import Mathlib

namespace Lex.LineageCap

def Chooser (φ : ℝ → ℝ) : Prop := Monotone φ ∧ ConcaveOn ℝ Set.univ φ

theorem chooser_min (c : ℝ) : Chooser fun x => min x c :=
  ⟨fun _ _ h => min_le_min_right c h, (concaveOn_id convex_univ).inf (concaveOn_const c convex_univ)⟩

lemma concave_two {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (x y : ℝ) : a * φ x + b * φ y ≤ φ (a * x + b * y) := by
  have := hφ.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simpa [smul_eq_mul] using this

noncomputable def val2 (φ : ℝ → ℝ) (p q g : ℝ) (H : ℝ → ℝ) (a b : ℝ) : ℝ :=
  q * φ (g - H (a + b)) + (p - q) * φ (g - H a) + (p - q) * φ (g - H b) + (1 - 2 * p + q) * φ (g - H 0)

noncomputable def val1 (φ : ℝ → ℝ) (p g : ℝ) (H : ℝ → ℝ) (σ : ℝ) : ℝ :=
  p * φ (g - H σ) + (1 - p) * φ (g - H 0)

theorem strong_eq (φ : ℝ → ℝ) (p g : ℝ) (H : ℝ → ℝ) (a b : ℝ) :
    val2 φ p p g H a b = val1 φ p g H (a + b) := by
  unfold val2 val1; ring

lemma mid_ge_ends {φ : ℝ → ℝ} (hφ : Chooser φ) {g h a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    φ (g - h * (a + b)) + φ (g - h * 0) ≤ φ (g - h * a) + φ (g - h * b) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0; simp
  · have hne : a + b ≠ 0 := hpos.ne'
    set l := a / (a + b) with hl
    have hl0 : 0 ≤ l := div_nonneg ha hpos.le
    have hl1 : 0 ≤ 1 - l := by
      rw [hl, sub_nonneg, div_le_one hpos]; linarith
    have e1 : l * (g - h * (a + b)) + (1 - l) * (g - h * 0) = g - h * a := by
      rw [hl]; field_simp; ring
    have e2 : (1 - l) * (g - h * (a + b)) + l * (g - h * 0) = g - h * b := by
      rw [hl]; field_simp; ring
    have c1 := concave_two hφ.2 hl0 hl1 (by ring) (g - h * (a + b)) (g - h * 0)
    have c2 := concave_two hφ.2 hl1 hl0 (by ring) (g - h * (a + b)) (g - h * 0)
    rw [e1] at c1; rw [e2] at c2
    nlinarith

theorem val2_anti_q {φ : ℝ → ℝ} (hφ : Chooser φ) {p q₁ q₂ g h a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : q₁ ≤ q₂) : val2 φ p q₂ g (fun x => h * x) a b ≤ val2 φ p q₁ g (fun x => h * x) a b := by
  have key := mid_ge_ends (g := g) (h := h) hφ ha hb
  simp only [val2]
  nlinarith [mul_le_mul_of_nonneg_left key (sub_nonneg.2 hq)]

theorem copies_ge_one_holder {φ : ℝ → ℝ} (hφ : Chooser φ) {p q g h a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : q ≤ p) : val1 φ p g (fun x => h * x) (a + b) ≤ val2 φ p q g (fun x => h * x) a b := by
  rw [← strong_eq]; exact val2_anti_q hφ ha hb hq

theorem split_even {φ : ℝ → ℝ} (hφ : Chooser φ) {p q g a b : ℝ} {H : ℝ → ℝ} (hq : q ≤ p)
    (hH : H ((a + b) / 2) ≤ (H a + H b) / 2) :
    val2 φ p q g H a b ≤ val2 φ p q g H ((a + b) / 2) ((a + b) / 2) := by
  have h1 : (1 / 2 : ℝ) * φ (g - H a) + (1 / 2) * φ (g - H b) ≤
      φ ((1 / 2) * (g - H a) + (1 / 2) * (g - H b)) :=
    concave_two hφ.2 (by norm_num) (by norm_num) (by norm_num) _ _
  have h2 : φ ((1 / 2) * (g - H a) + (1 / 2) * (g - H b)) ≤ φ (g - H ((a + b) / 2)) :=
    hφ.1 (by linarith)
  have hsum : (a + b) / 2 + (a + b) / 2 = a + b := add_halves (a + b)
  unfold val2
  rw [hsum]
  have hpq : 0 ≤ p - q := by linarith
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) hpq]

theorem split_strict {p q g h a b : ℝ} (hq : q < p) (hh : 0 < h) (hab : a < b) :
    val2 (fun x => min x (g - h * ((a + b) / 2))) p q g (fun x => h * x) a b <
      val2 (fun x => min x (g - h * ((a + b) / 2))) p q g (fun x => h * x) ((a + b) / 2) ((a + b) / 2) := by
  have hsum : (a + b) / 2 + (a + b) / 2 = a + b := add_halves (a + b)
  simp only [val2]
  rw [hsum]
  have m1 : min (g - h * a) (g - h * ((a + b) / 2)) = g - h * ((a + b) / 2) :=
    min_eq_right (by nlinarith)
  have m2 : min (g - h * b) (g - h * ((a + b) / 2)) = g - h * b :=
    min_eq_left (by nlinarith)
  rw [m1, m2, min_self]
  have hpos : 0 < (p - q) * (h * (b - a)) := mul_pos (by linarith) (mul_pos hh (by linarith))
  nlinarith

noncomputable def valE (φ : ℝ → ℝ) (p q G h σ : ℝ) : ℝ :=
  q * φ (G - h * σ) + 2 * (p - q) * φ (G - h * (σ / 2)) + (1 - 2 * p + q) * φ G

theorem mean_evenE (p q G h σ : ℝ) : valE id p q G h σ = G - h * p * σ := by
  simp only [valE, id]; ring

lemma contract3 {φ : ℝ → ℝ} (hφ : Chooser φ) {w₁ w₂ w₃ x₁ x₂ x₃ t c : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw₃ : 0 ≤ w₃) (hw : w₁ + w₂ + w₃ = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hmean : w₁ * x₁ + w₂ * x₂ + w₃ * x₃ ≤ w₁ * (t * x₁ + c) + w₂ * (t * x₂ + c) + w₃ * (t * x₃ + c)) :
    w₁ * φ x₁ + w₂ * φ x₂ + w₃ * φ x₃ ≤ w₁ * φ (t * x₁ + c) + w₂ * φ (t * x₂ + c) + w₃ * φ (t * x₃ + c) := by
  obtain ⟨m, hm⟩ : ∃ m, m = w₁ * x₁ + w₂ * x₂ + w₃ * x₃ := ⟨_, rfl⟩
  have e : w₁ * (t * x₁ + c) + w₂ * (t * x₂ + c) + w₃ * (t * x₃ + c) = t * m + c * (w₁ + w₂ + w₃) := by
    rw [hm]; ring
  rw [hw, mul_one] at e
  have hmc : (1 - t) * m ≤ c := by rw [← hm] at hmean; linarith
  have hJ : w₁ * φ x₁ + w₂ * φ x₂ + w₃ * φ x₃ ≤ φ m := by
    have := hφ.2.le_map_sum (t := Finset.univ) (w := ![w₁, w₂, w₃]) (p := ![x₁, x₂, x₃])
      (by intro i _; fin_cases i <;> simp [hw₁, hw₂, hw₃]) (by simp [Fin.sum_univ_three, hw])
      (by intro i _; exact Set.mem_univ _)
    simpa [Fin.sum_univ_three, smul_eq_mul, hm] using this
  have piece : ∀ x, t * φ x + (1 - t) * φ m ≤ φ (t * x + c) := fun x =>
    (concave_two hφ.2 ht0 (by linarith) (by ring) x m).trans (hφ.1 (by linarith))
  have p1 := mul_le_mul_of_nonneg_left (piece x₁) hw₁
  have p2 := mul_le_mul_of_nonneg_left (piece x₂) hw₂
  have p3 := mul_le_mul_of_nonneg_left (piece x₃) hw₃
  have pJ := mul_le_mul_of_nonneg_left hJ (by linarith : (0 : ℝ) ≤ 1 - t)
  have hs : (w₁ + w₂ + w₃) * ((1 - t) * φ m) = (1 - t) * φ m := by rw [hw, one_mul]
  nlinarith

theorem aggregate_down {φ : ℝ → ℝ} (hφ : Chooser φ) {p q G₁ G₂ h σ₁ σ₂ t : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p)
    (hr : 0 ≤ 1 - 2 * p + q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hσ : σ₁ = t * σ₂)
    (hmean : G₂ - h * p * σ₂ ≤ G₁ - h * p * σ₁) :
    valE φ p q G₂ h σ₂ ≤ valE φ p q G₁ h σ₁ := by
  have e1 : t * (G₂ - h * σ₂) + (G₁ - t * G₂) = G₁ - h * σ₁ := by rw [hσ]; ring
  have e2 : t * (G₂ - h * (σ₂ / 2)) + (G₁ - t * G₂) = G₁ - h * (σ₁ / 2) := by rw [hσ]; ring
  have e3 : t * G₂ + (G₁ - t * G₂) = G₁ := by ring
  have hw : q + 2 * (p - q) + (1 - 2 * p + q) = 1 := by ring
  have hm : q * (G₂ - h * σ₂) + 2 * (p - q) * (G₂ - h * (σ₂ / 2)) + (1 - 2 * p + q) * G₂ ≤
      q * (t * (G₂ - h * σ₂) + (G₁ - t * G₂)) + 2 * (p - q) * (t * (G₂ - h * (σ₂ / 2)) + (G₁ - t * G₂)) +
        (1 - 2 * p + q) * (t * G₂ + (G₁ - t * G₂)) := by
    rw [e1, e2, e3]; nlinarith
  have := contract3 hφ hq0 (by linarith) hr hw ht0 ht1 hm
  rw [e1, e2, e3] at this
  unfold valE; linarith

theorem aggregate_up_blocked {p q G₁ G₂ h σ₁ σ₂ : ℝ} (hq0 : 0 < q) (hqp : q ≤ p) (hr : 0 ≤ 1 - 2 * p + q)
    (hhσ : 0 ≤ h * σ₁) (hworse : G₂ - h * σ₂ < G₁ - h * σ₁) :
    valE (fun x => min x (G₁ - h * σ₁)) p q G₂ h σ₂ < valE (fun x => min x (G₁ - h * σ₁)) p q G₁ h σ₁ := by
  simp only [valE]
  have a1 : min (G₁ - h * σ₁) (G₁ - h * σ₁) = G₁ - h * σ₁ := min_self _
  have a2 : min (G₁ - h * (σ₁ / 2)) (G₁ - h * σ₁) = G₁ - h * σ₁ := min_eq_right (by nlinarith)
  have a3 : min G₁ (G₁ - h * σ₁) = G₁ - h * σ₁ := min_eq_right (by linarith)
  have b1 : min (G₂ - h * σ₂) (G₁ - h * σ₁) = G₂ - h * σ₂ := min_eq_left hworse.le
  have b2 := min_le_right (G₂ - h * (σ₂ / 2)) (G₁ - h * σ₁)
  have b3 := min_le_right G₂ (G₁ - h * σ₁)
  rw [a1, a2, a3, b1]
  have hpq : 0 ≤ 2 * (p - q) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left b2 hpq, mul_le_mul_of_nonneg_left b3 hr, mul_lt_mul_of_pos_left hworse hq0]

noncomputable def utilE (p q G : ℝ) (H : ℝ → ℝ) (σ : ℝ) : ℝ :=
  G - q * H σ - 2 * (p - q) * H (σ / 2)

theorem utilE_eq (p q G : ℝ) (H : ℝ → ℝ) (σ : ℝ) :
    utilE p q G H σ = G - 2 * p * H (σ / 2) - q * (H σ - 2 * H (σ / 2)) := by
  unfold utilE; ring

theorem threshold_mono {p q₁ q₂ G₁ G₂ σ₁ σ₂ : ℝ} {H : ℝ → ℝ} (hq : q₁ ≤ q₂)
    (hc : H σ₁ - 2 * H (σ₁ / 2) ≤ H σ₂ - 2 * H (σ₂ / 2)) :
    utilE p q₁ G₁ H σ₁ - utilE p q₁ G₂ H σ₂ ≤ utilE p q₂ G₁ H σ₁ - utilE p q₂ G₂ H σ₂ := by
  rw [utilE_eq, utilE_eq, utilE_eq, utilE_eq]
  nlinarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.2 hq)]

end Lex.LineageCap
