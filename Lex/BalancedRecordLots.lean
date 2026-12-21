import Lex.DrawBandOrder
import Lex.CostlyTwoGroupOrder

namespace Lex.BalancedRecordLots

open Set DrawRanges DrawBandOrder MinCascade

theorem incr_lower_longer (φ : ℝ → ℝ) (hφ : Monotone φ) (hc : ConcaveOn ℝ univ φ)
    {a₁ a₂ b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) (h2 : a₂ ≤ b₂) (hlen : b₂ - b₁ ≤ a₂ - a₁) :
    φ b₂ - φ b₁ ≤ φ a₂ - φ a₁ := by
  set ℓ := b₂ - b₁ with hℓ
  have hm : φ a₁ ≤ φ (a₂ - ℓ) := hφ (by linarith)
  have hs := Chooser.secant_le'_of_concave hc (x₁ := a₂ - ℓ) (y₁ := a₂) (x₂ := b₂ - ℓ) (y₂ := b₂)
    (by linarith) (by linarith) (by linarith) h2
  have e1 : a₂ - (a₂ - ℓ) = ℓ := by ring
  have e2 : b₂ - (b₂ - ℓ) = ℓ := by ring
  rw [e1, e2] at hs
  have hb1 : b₂ - ℓ = b₁ := by rw [hℓ]; ring
  rw [hb1] at hs
  rcases (sub_nonneg.2 hb).eq_or_lt with h0 | hpos
  · have : b₁ = b₂ := by linarith
    rw [this, sub_self]
    have : φ a₁ ≤ φ a₂ := hφ (by linarith)
    linarith
  · have := le_of_mul_le_mul_right hs hpos
    linarith

theorem incr_lower_longer_false :
    ¬ ∀ φ : ℝ → ℝ, Monotone φ → ConcaveOn ℝ univ φ → ∀ a₁ a₂ b₁ b₂ : ℝ, a₂ ≤ b₂ → b₂ - b₁ ≤ a₂ - a₁ →
      φ b₂ - φ b₁ ≤ φ a₂ - φ a₁ := by
  intro h
  have := h (fun x => min x 1) (chooser_min 1).1 (chooser_min 1).2 1 0 3 1 (by norm_num) (by norm_num)
  norm_num at this

noncomputable def lotV (g D H : ℝ) (φ : ℝ → ℝ) (c : ℝ) : ℝ :=
  (c * φ (-g - D) + (1 - c) * φ (-g)) + φ (-g) + φ 0 + (c * φ 0 + (1 - c) * φ (-H))

theorem lotV_zero (g D H : ℝ) (φ : ℝ → ℝ) : lotV g D H φ 0 = φ (-g) + φ (-g) + φ 0 + φ (-H) := by
  unfold lotV; ring

theorem lotV_one (g D H : ℝ) (φ : ℝ → ℝ) : lotV g D H φ 1 = φ (-g - D) + φ (-g) + φ 0 + φ 0 := by
  unfold lotV; ring

theorem lotV_sub_zero (g D H : ℝ) (φ : ℝ → ℝ) (c : ℝ) :
    lotV g D H φ c - lotV g D H φ 0 = c * ((φ 0 - φ (-H)) - (φ (-g) - φ (-g - D))) := by
  unfold lotV; ring

theorem lotV_sub_one (g D H : ℝ) (φ : ℝ → ℝ) (c : ℝ) :
    lotV g D H φ c - lotV g D H φ 1 = (1 - c) * ((φ (-g) - φ (-g - D)) - (φ 0 - φ (-H))) := by
  unfold lotV; ring

theorem acquittal_ex_post {g D H c : ℝ} (hg : 0 ≤ g) (hH : 0 ≤ H) (hHD : H ≤ D) (hc : 0 ≤ c) {φ : ℝ → ℝ}
    (hφ : Chooser φ) : lotV g D H φ c ≤ lotV g D H φ 0 := by
  have h := incr_lower_longer φ hφ.1 hφ.2 (a₁ := -g - D) (a₂ := -g) (b₁ := -H) (b₂ := 0) (by linarith)
    (by linarith) (by linarith)
  have e := lotV_sub_zero g D H φ c
  have : c * ((φ 0 - φ (-H)) - (φ (-g) - φ (-g - D))) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (by linarith)
  linarith

theorem acquittal_ex_post_false :
    ¬ ∀ φ : ℝ → ℝ, Chooser φ → ∀ g D H c : ℝ, 0 ≤ g → H ≤ D → 0 ≤ c → lotV g D H φ c ≤ lotV g D H φ 0 := by
  intro h
  have := h (fun x => min x 0) (chooser_min 0) 1 (-1) (-2) 1 (by norm_num) (by norm_num) (by norm_num)
  unfold lotV at this
  norm_num at this

theorem conviction_ex_post {D H c : ℝ} (hDH : D ≤ H) (hc : c ≤ 1) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    lotV 0 D H φ c ≤ lotV 0 D H φ 1 := by
  have e := lotV_sub_one 0 D H φ c
  have hm : φ (-H) ≤ φ (-D) := hφ (by linarith)
  have : (1 - c) * ((φ (-0) - φ (-0 - D)) - (φ 0 - φ (-H))) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
    simp only [neg_zero, zero_sub]; linarith
  linarith

theorem strict_util {g D H c : ℝ} (hHD : H < D) (hc : 0 < c) : lotV g D H id c < lotV g D H id 0 := by
  have e := lotV_sub_zero g D H id c
  simp only [id] at e
  nlinarith

theorem strict_util_conv {g D H c : ℝ} (hDH : D < H) (hc : c < 1) : lotV g D H id c < lotV g D H id 1 := by
  have e := lotV_sub_one g D H id c
  simp only [id] at e
  nlinarith

theorem acquittal_alone {g D H : ℝ} (hg : 0 ≤ g) (hH : 0 ≤ H) (hHD : H < D) {S : Set ℝ} (hS : S ⊆ Icc 0 1)
    (h0 : (0 : ℝ) ∈ S) (Free Rights : ℝ → Prop) (hc : ∀ P ∈ [Free, Rights], ∀ a ∈ S, ∀ b ∈ S, P a → P b)
    {mA mB L : ℝ} (hm : mA ≤ mB) :
    undom [SuffD (lotV g D H) (lotV g D H) S, Free, Rights, FloorR mA mB L] S = {0} := by
  have hle : ∀ u ∈ S, ∀ φ, Chooser φ → lotV g D H φ u ≤ lotV g D H φ 0 :=
    fun u hu φ hφ => acquittal_ex_post hg hH hHD.le (hS hu).1 hφ
  refine CostlyTwoGroupOrder.undom_eq_singleton _ h0 fun t ht hne => ⟨fun P hP hPt => ?_, ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact fun u hu _ φ hφ => hle u hu φ hφ
    · exact hc _ (by simp) t ht 0 h0 hPt
    · exact hc _ (by simp) t ht 0 h0 hPt
    · refine ⟨fun _ => ?_, fun h => absurd h (lt_irrefl 0)⟩
      rcases lt_or_eq_of_le (hS ht).2 with h1 | h1
      · exact hPt.1 h1
      · exact le_trans (hPt.2 (by rw [h1]; exact one_pos)) hm
  · refine ⟨SuffD (lotV g D H) (lotV g D H) S, by simp, fun u hu _ φ hφ => hle u hu φ hφ, fun hsuff => ?_⟩
    have htpos : 0 < t := lt_of_le_of_ne (hS ht).1 (Ne.symm hne)
    have hb : DrawRanges.Beats (lotV g D H) 0 t :=
      ⟨fun φ hφ => hle t ht φ hφ, id, chooser_id, strict_util hHD htpos⟩
    have := hsuff 0 h0 hb id chooser_id
    exact absurd (strict_util hHD htpos) (not_lt.2 this)

end Lex.BalancedRecordLots
