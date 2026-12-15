import Lex.ConstFamiliesII
import Lex.APCommonFactor

namespace Lex
namespace LineageCharter

open Filter Topology

theorem unanimity_success_le_exp {q : ℝ} (hq1 : q ≤ 1) (n : ℕ) :
    (1 - q) ^ n ≤ Real.exp (-(q * n)) := by
  have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  have h2 : (1 - q) ^ n ≤ Real.exp (-q) ^ n := pow_le_pow_left₀ (by linarith) h1 n
  rw [← Real.exp_nat_mul] at h2
  calc (1 - q) ^ n ≤ Real.exp (n * -q) := h2
    _ = Real.exp (-(q * n)) := by ring_nf

theorem exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  have h := Real.exp_one_gt_d9
  rw [Real.exp_neg]
  rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  norm_num
  linarith

theorem holdout_gt_half {q : ℝ} (hq1 : q ≤ 1) {n : ℕ} (hn : 1 ≤ q * n) :
    1 / 2 < 1 - (1 - q) ^ n := by
  have h1 := unanimity_success_le_exp hq1 n
  have h2 : Real.exp (-(q * n)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  linarith [exp_neg_one_lt_half]

theorem unanimity_success_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Tendsto (fun n : ℕ => (1 - q) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

theorem taking_wins_of_qn {φ : ℝ → ℝ} (hφ : Chooser φ) {w S x q : ℝ} (hx : 0 ≤ x) (hxS : x ≤ S)
    (hq1 : q ≤ 1) {n : ℕ} (hn : 1 ≤ q * n) :
    ConstFamiliesII.vCons φ w S x (1 - (1 - q) ^ n) ≤ ConstFamiliesII.vTake φ w S := by
  have hp : 0 ≤ (1 - q) ^ n := pow_nonneg (by linarith) n
  exact ConstFamiliesII.take_ge_cons_of_half hφ hx hxS (holdout_gt_half hq1 hn).le (by linarith)

noncomputable def vChart (φ : ℝ → ℝ) (w S d : ℝ) : ℝ := φ (w - d) + φ (w + S)

noncomputable def vUnan (φ : ℝ → ℝ) (w S d h : ℝ) : ℝ := (1 - h) * vChart φ w S d + h * (φ w + φ w)

theorem chart_sub_unan (φ : ℝ → ℝ) (w S d h : ℝ) :
    vChart φ w S d - vUnan φ w S d h = h * (vChart φ w S d - (φ w + φ w)) := by
  unfold vUnan; ring

theorem unan_le_chart_iff (φ : ℝ → ℝ) {w S d h : ℝ} (hh : 0 < h) :
    vUnan φ w S d h ≤ vChart φ w S d ↔ φ w + φ w ≤ vChart φ w S d := by
  have e := chart_sub_unan φ w S d h
  constructor
  · intro hle
    by_contra hc
    rw [not_le] at hc
    have := mul_neg_of_pos_of_neg hh (sub_neg.2 hc)
    linarith
  · intro hle
    have : 0 ≤ h * (vChart φ w S d - (φ w + φ w)) := mul_nonneg hh.le (by linarith)
    linarith

theorem chart_verdict_indep_h (φ : ℝ → ℝ) {w S d h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') :
    vUnan φ w S d h ≤ vChart φ w S d ↔ vUnan φ w S d h' ≤ vChart φ w S d := by
  rw [unan_le_chart_iff φ hh, unan_le_chart_iff φ hh']

theorem chart_verdict_indep_n (φ : ℝ → ℝ) {w S d q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    vUnan φ w S d (1 - (1 - q) ^ n) ≤ vChart φ w S d ↔ φ w + φ w ≤ vChart φ w S d := by
  apply unan_le_chart_iff
  have : (1 - q) ^ n < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  linarith

theorem chart_every_chooser {φ : ℝ → ℝ} (hφ : Chooser φ) {w S d h : ℝ} (hd : d ≤ 0) (hS : 0 ≤ S) (hh : 0 ≤ h) :
    vUnan φ w S d h ≤ vChart φ w S d := by
  have e := chart_sub_unan φ w S d h
  have h1 : φ w ≤ φ (w - d) := hφ.1 (by linarith)
  have h2 : φ w ≤ φ (w + S) := hφ.1 (by linarith)
  have : 0 ≤ h * (vChart φ w S d - (φ w + φ w)) := mul_nonneg hh (by unfold vChart; linarith)
  linarith

theorem chart_util_iff {w S d h : ℝ} (hh : 0 < h) : vUnan id w S d h ≤ vChart id w S d ↔ d ≤ S := by
  rw [unan_le_chart_iff id hh]
  simp only [vChart, id]
  constructor <;> intro h <;> linarith

theorem chart_cautious_lt {w S d h : ℝ} (hd : 0 < d) (hS : 0 ≤ S) (hh : 0 < h) :
    vChart (fun z => min z w) w S d < vUnan (fun z => min z w) w S d h := by
  simp only [vUnan, vChart]
  rw [min_eq_left (by linarith : w - d ≤ w), min_eq_right (by linarith : w ≤ w + S), min_self]
  nlinarith

theorem balanced_share {a n r : ℝ} (hr : r ≠ 0) : (r * a) / (r * n) = a / n := by
  rw [mul_div_mul_left a n hr]

theorem single_copy_gain {a n : ℝ} (hn : 0 < n) (han : a < n) : a / n < (a + 1) / (n + 1) := by
  rw [div_lt_div_iff₀ hn (by linarith)]
  nlinarith

theorem single_copy_loss {b n : ℝ} (hn : 0 < n) (hb : 0 < b) : b / (n + 1) < b / n :=
  div_lt_div_of_pos_left hb hn (by linarith)

theorem single_copy_shift_le {a n : ℝ} (hn : 0 < n) (ha : 0 ≤ a) :
    (a + 1) / (n + 1) - a / n ≤ 1 / (n + 1) := by
  have hn1 : 0 < n + 1 := by linarith
  have e : (a + 1) / (n + 1) - a / n = (n - a) / (n * (n + 1)) := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ (by positivity) hn1]
  nlinarith

theorem proRata_ge_copierBorne {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℝ} (hn : 1 ≤ n) (w : ℝ) :
    (n - 1) * φ w + 2 * φ (w / 2) ≤ (n + 1) * φ (n * w / (n + 1)) := by
  have hn1 : 0 < n + 1 := by linarith
  have ha : 0 ≤ (n - 1) / (n + 1) := div_nonneg (by linarith) hn1.le
  have hb : 0 ≤ 2 / (n + 1) := div_nonneg (by norm_num) hn1.le
  have hab : (n - 1) / (n + 1) + 2 / (n + 1) = 1 := by
    field_simp
    ring
  have hc := hφ.2.2 (Set.mem_univ w) (Set.mem_univ (w / 2)) ha hb hab
  simp only [smul_eq_mul] at hc
  have he : (n - 1) / (n + 1) * w + 2 / (n + 1) * (w / 2) = n * w / (n + 1) := by
    field_simp
    ring
  rw [he] at hc
  have := mul_le_mul_of_nonneg_left hc hn1.le
  have e2 : (n + 1) * ((n - 1) / (n + 1) * φ w + 2 / (n + 1) * φ (w / 2)) = (n - 1) * φ w + 2 * φ (w / 2) := by
    field_simp
  linarith

theorem copierBorne_test_iff {H S : ℝ} : H ≤ (H / 2 + (H / 2 + S)) / 2 ↔ H ≤ S := by
  constructor <;> intro h <;> linarith

theorem lineage_test_iff {n m S : ℝ} (hn : 0 ≤ n) : m ≤ (n * m + S) / (n + 1) ↔ m ≤ S := by
  rw [le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem proRata_test_iff {n w S : ℝ} (hn : 0 ≤ n) :
    w ≤ (n * w / (n + 1) + (n * w / (n + 1) + S)) / 2 ↔ 2 * w / (n + 1) ≤ S := by
  have hn1 : 0 < n + 1 := by linarith
  have e : (n * w / (n + 1) + (n * w / (n + 1) + S)) / 2 = w - w / (n + 1) + S / 2 := by
    field_simp
    ring
  have e2 : 2 * w / (n + 1) = 2 * (w / (n + 1)) := by ring
  rw [e, e2]
  constructor <;> intro h <;> linarith

theorem proRata_overcopies {n w : ℝ} (hn : 1 < n) (hw : 0 < w) :
    w ≤ (n * w / (n + 1) + (n * w / (n + 1) + 2 * w / (n + 1))) / 2 ∧
      (n * w + 2 * w / (n + 1)) / (n + 1) < w := by
  have hn1 : 0 < n + 1 := by linarith
  refine ⟨(proRata_test_iff (by linarith)).2 le_rfl, ?_⟩
  rw [div_lt_iff₀ hn1]
  have e : n * w + 2 * w / (n + 1) = (n * w * (n + 1) + 2 * w) / (n + 1) := by
    field_simp
  rw [e, div_lt_iff₀ hn1]
  nlinarith

section Condition

variable {Terms Copy : Type*} (consents : Terms → Copy → Prop)

def MadeUnder (made : Terms → Copy → Prop) : Prop := ∀ T c, made T c → consents T c

theorem made_consents {made : Terms → Copy → Prop} (hm : MadeUnder consents made) (T : Terms) :
    ∀ c, made T c → consents T c :=
  fun c hc => hm T c hc

end Condition

theorem condition_test_passes_harm {Terms Copy : Type*} {consents made : Terms → Copy → Prop}
    (hm : MadeUnder consents made) (T : Terms) {w S d h : ℝ} (hd : 0 < d) (hS : 0 ≤ S) (hh : 0 < h) :
    (∀ c, made T c → consents T c) ∧
      vChart (fun z => min z w) w S d < vUnan (fun z => min z w) w S d h :=
  ⟨made_consents consents hm T, chart_cautious_lt hd hS hh⟩

theorem consentExcused_of_le {W : World} {C : Contract W} {l l' : C.Law}
    (h : ∀ s b, C.suffering l s b ≤ C.suffering l' s b) : Contract.ConsentExcused C l l' :=
  fun s b hlt => absurd (lt_of_lt_of_le hlt (h s b)) (lt_irrefl _)

theorem charter_exposure_post {W : World} {C : Contract W} {cap : W.Being → Prop} {b : W.Being}
    {w w' : C.State → W.Being → ℝ} (h : HybridRisk.OwnPair C b w w') {w₀ : ℝ} (hsure : ∀ s, w' s b = w₀)
    (hc : ∀ a, cap a → APCommonFactor.ConductOnly C w a) {s₀ : C.State} (hdown : w s₀ b < w₀) :
    ¬ APCommonFactor.PrefersF C cap (APCommonFactor.kG C) w w' :=
  APCommonFactor.victim_post_G h hsure hc hdown

end LineageCharter
end Lex
