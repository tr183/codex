import Lex.UnequalPayers
import Lex.Defence

namespace Lex.ChancesThatDiffer

open Finset Contract

def before (g b aR H D : ℝ) : ℝ := g * aR - b * H - D

def after (g q r b aR H θ : ℝ) : ℝ := g * aR + r * (θ * aR) - q * (θ * H) - b * H

theorem prior_minus_after (g q r b aR H θ D : ℝ) : before g b aR H D - after g q r b aR H θ = θ * (q * H - r * aR) - D := by
  unfold before after; ring

theorem prior_beats_after_iff {g q r b aR H θ D : ℝ} : after g q r b aR H θ < before g b aR H D ↔ D < θ * (q * H - r * aR) := by
  have := prior_minus_after g q r b aR H θ D
  constructor <;> intro h <;> linarith

theorem at_once_no_worse {g q r b aR H θ D : ℝ} (hr : 0 ≤ r) (hθ : 0 ≤ θ) (ha : 0 ≤ aR) (h : q * θ * H ≤ D) : before g b aR H D ≤ after g q r b aR H θ := by
  have := prior_minus_after g q r b aR H θ D
  nlinarith [mul_nonneg hθ (mul_nonneg hr ha)]

theorem one_chance (p aR H θ D : ℝ) : before ((1 - p) ^ 2) (p ^ 2) aR H D = Defence.prior p aR H D ∧
    after ((1 - p) ^ 2) (p * (1 - p)) (p * (1 - p)) (p ^ 2) aR H θ = Defence.expost p θ aR H := by
  constructor
  · unfold before Defence.prior Peace.concur2; ring
  · unfold after Defence.expost; ring

noncomputable def threshold (D H G : ℝ) : ℝ := D / (D + (H - G))

theorem threshold_mono {D D' H H' G G' : ℝ} (hD : 0 ≤ D) (h1 : D ≤ D') (h2 : G ≤ G') (h3 : H' ≤ H) (hG : G' < H') : threshold D H G ≤ threshold D' H' G' := by
  unfold threshold
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul h1 (show H' - G' ≤ H - G by linarith) (by linarith) (by linarith : 0 ≤ D')]

theorem measure_pays_iff {q D H G : ℝ} (hD : 0 ≤ D) (hG : G < H) : (1 - q) * D ≤ q * (H - G) ↔ threshold D H G ≤ q := by
  unfold threshold
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

theorem threshold_above_iff {D h G s : ℝ} (hD : 0 ≤ D) (hG : G < h) (hh : 0 < h) : s / h < threshold D h G ↔ s * (h - G) < D * (h - s) := by
  unfold threshold
  rw [div_lt_div_iff₀ hh (by linarith)]
  constructor <;> intro H <;> linarith

theorem threshold_above {D h G s : ℝ} (hG : G < h) (hs : 0 < s) (hsG : s ≤ G) (hsD : s < D) : s / h < threshold D h G :=
  (threshold_above_iff (by linarith) hG (by linarith)).2 (by nlinarith [mul_lt_mul_of_pos_right hsD (show 0 < h - s by linarith), mul_le_mul_of_nonneg_left (show h - G ≤ h - s by linarith) hs.le])

theorem threshold_below {D h G s : ℝ} (hD : 0 ≤ D) (hs : s < h) (hs0 : 0 ≤ s) (hsG : G ≤ s) (hsD : D ≤ s) : threshold D h G ≤ s / h :=
  not_lt.1 fun H => by
    have := (threshold_above_iff hD (by linarith) (by linarith)).1 H
    nlinarith [mul_le_mul_of_nonneg_right hsD (show 0 ≤ h - s by linarith), mul_le_mul_of_nonneg_left (show h - s ≤ h - G by linarith) hs0]

theorem deterred_iff {G p p₀ K K₀ f : ℝ} (h : p₀ < p) : G - p * (K + f) ≤ -(p₀ * (K₀ + f)) ↔ (G - p * K + p₀ * K₀) / (p - p₀) ≤ f := by
  rw [div_le_iff₀ (sub_pos.2 h)]
  constructor <;> intro H <;> linarith

theorem no_fine_deters {G p p₀ K K₀ f : ℝ} (h : p ≤ p₀) (hf : 0 ≤ f) (hG : p * K - p₀ * K₀ < G) : ¬ G - p * (K + f) ≤ -(p₀ * (K₀ + f)) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) hf]

theorem replace_conviction {pG pI s cG cI : ℝ} (h0 : 0 ≤ pG) (h : pG ≤ pI) (h1 : cI ≤ cG) (h2 : cG ≤ s) : pG * s - pI * s ≤ pG * cG - pI * cI := by
  nlinarith [mul_le_mul h (show s - cG ≤ s - cI by linarith) (by linarith) (by linarith : 0 ≤ pI)]

theorem margin_meets_iff {a b l δ : ℝ} (hl : 1 < l) : a ≤ l * b + δ * (l - 1) ↔ (a - l * b) / (l - 1) ≤ δ := by
  rw [div_le_iff₀ (sub_pos.2 hl)]
  constructor <;> intro H <;> linarith

theorem no_margin_for_all {a b : ℝ} (hab : b < a) (δ : ℝ) : ∃ l, 1 < l ∧ l * b + δ * (l - 1) < a := by
  have hk : 0 < |b + δ| + 1 := by positivity
  refine ⟨1 + (a - b) / (2 * (|b + δ| + 1)), by linarith [div_pos (sub_pos.2 hab) (show 0 < 2 * (|b + δ| + 1) by linarith)], ?_⟩
  set e := (a - b) / (2 * (|b + δ| + 1)) with he
  have he0 : 0 < e := div_pos (sub_pos.2 hab) (by linarith)
  have h1 : e * (2 * (|b + δ| + 1)) = a - b := by rw [he]; field_simp
  have h2 : (b + δ) * e ≤ |b + δ| * e := mul_le_mul_of_nonneg_right (le_abs_self _) he0.le
  nlinarith

theorem exclusion_worth {dI dG uI uG s a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : s * dI ≤ uI) (h2 : uG ≤ s * dG) : s * (a * dI - b * dG) ≤ a * uI - b * uG := by
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

theorem removal_true_ground_iff {q K G g : ℝ} (hg : 0 < g) (h0 : 0 ≤ q) (h1 : q ≤ 1) : q * G + (1 - q) * g < q * K ↔ G < K ∧ g / (g + (K - G)) < q := by
  constructor
  · intro H
    have hK : G < K := by
      by_contra hn
      nlinarith [mul_nonneg h0 (sub_nonneg.2 (not_lt.1 hn)), mul_nonneg (sub_nonneg.2 h1) hg.le]
    exact ⟨hK, by rw [div_lt_iff₀ (by linarith)]; linarith⟩
  · rintro ⟨hK, H⟩
    rw [div_lt_iff₀ (by linarith)] at H
    linarith

theorem best_lesser_measure_iff {M : Type*} {A : Finset M} (hA : A.Nonempty) {c f : M → ℝ} {k D : ℝ} :
    D < A.inf' hA (fun m => c m + f m * k) ↔ ∀ m ∈ A, D - c m < f m * k := by
  rw [lt_inf'_iff]
  exact forall₂_congr fun m _ => by constructor <;> intro h <;> linarith

theorem stop_best {a : ℕ → ℝ} (ha : Antitone a) {N : ℕ} (before : ∀ n < N, 0 ≤ a n) (last : a N ≤ 0) (n : ℕ) : ∑ i ∈ range n, a i ≤ ∑ i ∈ range N, a i := by
  rcases le_total n N with h | h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun i hi _ => before i (mem_range.1 hi)
  · rw [← sum_range_add_sum_Ico a h]
    have : ∑ i ∈ Ico N n, a i ≤ 0 := sum_nonpos fun i hi => (ha (mem_Ico.1 hi).1).trans last
    linarith

theorem three_better_iff {e₁ e₂ e₃ : ℝ} : e₂ + e₃ < e₁ / 3 + 2 * e₂ / 3 + e₃ ↔ e₂ < e₁ := by
  constructor <;> intro h <;> linarith

theorem joint_check {p r : ℝ} : (0 < p - r ↔ r < p) ∧ (p - r < p - p ^ 2 ↔ p ^ 2 < r) :=
  ⟨sub_pos, by constructor <;> intro h <;> linarith⟩

theorem defends_between {d hp hl q : ℝ} (hd : 0 < d) (h0 : 0 < hl) (h : hl < hp) :
    d / (d + hp) < d / (d + hl) ∧ (((1 - q) * d ≤ q * hp ∧ ¬ (1 - q) * d ≤ q * hl) ↔ d / (d + hp) ≤ q ∧ q < d / (d + hl)) := by
  refine ⟨div_lt_div_of_pos_left hd (by linarith) (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith), lt_div_iff₀ (by linarith), not_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem act_beside_harm_iff {p r A : ℝ} (hA : 0 < A) (hr : 0 ≤ r) (hp : p ≤ 1) : p * A < (p + r - p * r) * A ↔ 0 < r ∧ p < 1 := by
  rw [mul_lt_mul_iff_left₀ hA]
  constructor
  · intro h
    have h1 : 0 < r * (1 - p) := by linarith
    exact ⟨lt_of_le_of_ne hr fun h0 => by rw [← h0] at h1; simp at h1, lt_of_le_of_ne hp fun h0 => by rw [h0] at h1; simp at h1⟩
  · rintro ⟨h1, h2⟩
    linarith [mul_pos h1 (sub_pos.2 h2)]

theorem judge_risks_more_iff {e₁ d : ℝ} : (∀ v : ℝ, 0 ≤ v → d * v ≤ (1 - e₁) * v) ↔ d ≤ 1 - e₁ :=
  ⟨fun h => by simpa using h 1 zero_le_one, fun h _ hv => mul_le_mul_of_nonneg_right h hv⟩

theorem record_lowers {p b d : ℝ} {n : ℕ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 ≤ b * d) (h1 : b * d ≤ 1) (hn : n ≠ 0) :
    p * (1 - b * d) ^ n / (p * (1 - b * d) ^ n + (1 - p)) ≤ p ∧ (p * (1 - b * d) ^ n / (p * (1 - b * d) ^ n + (1 - p)) < p ↔ 0 < b * d) := by
  have hx0 : 0 ≤ (1 - b * d) ^ n := pow_nonneg (by linarith) n
  have hx1 : (1 - b * d) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hden : 0 < p * (1 - b * d) ^ n + (1 - p) := by nlinarith [mul_nonneg hp0.le hx0]
  have hq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.2 hp1)
  refine ⟨by rw [div_le_iff₀ hden]; nlinarith [mul_nonneg hq.le (sub_nonneg.2 hx1)], ?_⟩
  rw [div_lt_iff₀ hden]
  constructor
  · intro H
    refine lt_of_le_of_ne h0 fun e => ?_
    rw [← e] at H
    simp at H
  · intro hbd
    have : (1 - b * d) ^ n < 1 := pow_lt_one₀ (by linarith) (by linarith) hn
    nlinarith [mul_pos hq (sub_pos.2 this)]

theorem few_bad_iff {p a b : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 < a) (hb : 0 < b) : p * a / (p * a + (1 - p) * b) ≤ 1 / 2 ↔ p * a ≤ (1 - p) * b := by
  have hden : 0 < p * a + (1 - p) * b := by
    rcases hp.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h ha, mul_nonneg (sub_nonneg.2 hp1) hb.le]
  rw [div_le_div_iff₀ hden two_pos]
  constructor <;> intro h <;> linarith

theorem silence_iff {ξ m a b : ℝ} (hξ : 0 ≤ ξ) (hξ1 : ξ < 1) (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 < b) : ξ * m * a < (1 - ξ) * b ↔ ξ * a / (ξ * a + (1 - ξ) * b) < 1 / (1 + m) := by
  have h1 : 0 < ξ * a + (1 - ξ) * b := by nlinarith [mul_nonneg hξ ha, mul_pos (sub_pos.2 hξ1) hb]
  rw [div_lt_div_iff₀ h1 (by linarith)]
  constructor <;> intro h <;> linarith

theorem exhaust_iff {cL cS qL pS r H : ℝ} : cL + qL * cS + r * H ≤ cS + pS * H ↔ cL ≤ (1 - qL) * cS + (pS - r) * H := by
  constructor <;> intro h <;> linarith

theorem guarantee_holds_iff {δ p₀ p₁ cB r : ℝ} (hδ : 0 < δ) (h : p₀ < p₁) : δ * (r * p₀ + (1 - r) * p₁) - p₀ ≤ cB ↔ (δ * p₁ - p₀ - cB) / (δ * (p₁ - p₀)) ≤ r := by
  rw [div_le_iff₀ (mul_pos hδ (sub_pos.2 h))]
  constructor <;> intro H <;> linarith

section Example

example : after (7 / 10) (1 / 5) (1 / 20) (1 / 20) 40 100 (1 / 2) < before (7 / 10) (1 / 20) 40 100 8 ∧ ¬ after (7 / 10) (1 / 5) (1 / 20) (1 / 20) 40 100 (1 / 2) < before (7 / 10) (1 / 20) 40 100 10 := by
  rw [prior_beats_after_iff, prior_beats_after_iff]; norm_num

example : (100 - (1 / 5 : ℝ) * 100 + 1 / 25 * 50) / (1 / 5 - 1 / 25) = 1025 / 2 := by norm_num

example : (1 / 20 : ℝ) * 10 - 1 / 2 * 10 ≤ 1 / 20 * 4 - 1 / 2 * 3 := replace_conviction (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (2 : ℝ) / 20 < threshold 5 20 3 ∧ threshold 5 20 3 = 5 / 22 := ⟨threshold_above (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num [threshold]⟩

example (n : ℕ) : ∑ i ∈ range n, ((3 : ℝ) - i) ≤ ∑ i ∈ range 3, ((3 : ℝ) - i) :=
  stop_best (a := fun i : ℕ => (3 : ℝ) - i) (fun _ _ h => sub_le_sub_left (Nat.cast_le.2 h) _) (N := 3)
    (fun n hn => sub_nonneg.2 (by exact_mod_cast hn.le)) (by norm_num) n

example : (1 / 2 : ℝ) * (1 - 1 / 2 * (1 / 3)) ^ 4 / (1 / 2 * (1 - 1 / 2 * (1 / 3)) ^ 4 + (1 - 1 / 2)) < 1 / 2 :=
  (record_lowers (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2 (by norm_num)

example : (1 - 1 / 2 : ℝ) * 6 ≤ 1 / 2 * 10 ∧ ¬ (1 - 1 / 2 : ℝ) * 6 ≤ 1 / 2 * 4 := ((defends_between (by norm_num) (by norm_num) (by norm_num)).2).2 (by norm_num)

end Example

end Lex.ChancesThatDiffer
