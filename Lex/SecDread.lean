import Lex.DreadSym
import Lex.MinPremises

namespace Lex.SecDread

open Lex.OneOffKilling Lex.KillingRegime Lex.DreadSym

theorem ban_sym_of_le {n P Q A D dB dP L : ℝ} (hP : 0 ≤ P) (hPQ : P ≤ Q) (hA : 0 ≤ A) (hQA : Q + A ≤ n)
    (hD : 0 ≤ D) (hB : 0 ≤ dB) (hdd : dB ≤ dP) (hL : 0 ≤ L) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    rv n Q A D dP L φ ≤ lv n P D dB φ := by
  unfold rv lv
  have a1 := hφ.1 (neg_le_neg (show D + dB ≤ D + dP by linarith))
  have a2 := hφ.1 (neg_le_neg (show dB ≤ L + dP by linarith))
  have a3 := hφ.1 (neg_le_neg hdd)
  have a4 := hφ.1 (neg_le_neg (show dB ≤ D + dB by linarith))
  have p1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ Q by linarith)
  have p2 := mul_le_mul_of_nonneg_left a2 hA
  have p3 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ n - Q - A by linarith)
  have p4 := mul_nonneg (show 0 ≤ Q - P by linarith) (show 0 ≤ φ (-dB) - φ (-(D + dB)) by linarith)
  nlinarith

theorem ban_sym_fails {n P Q A D dB dP L : ℝ} (hP : 0 < P) (hdd : dP < dB) (hD : 0 ≤ D) (hLD : L ≤ D) (hP0 : 0 ≤ dP)
    (hBD : dB ≤ D + dP) :
    lv n P D dB (fun z => min z (-(D + dP))) < rv n Q A D dP L (fun z => min z (-(D + dP))) := by
  unfold lv rv
  beta_reduce
  rw [min_eq_left (by linarith : -(D + dB) ≤ -(D + dP)), min_eq_right (by linarith : -(D + dP) ≤ -dB),
    min_self, min_eq_right (by linarith : -(D + dP) ≤ -(L + dP)), min_eq_right (by linarith : -(D + dP) ≤ -dP)]
  nlinarith

theorem ban_sym_iff {n P Q A D dB dP L : ℝ} (hP : 0 < P) (hPQ : P ≤ Q) (hA : 0 ≤ A) (hQA : Q + A ≤ n)
    (hD : 0 ≤ D) (hB : 0 ≤ dB) (hP0 : 0 ≤ dP) (hL : 0 ≤ L) (hLD : L ≤ D) (hBD : dB ≤ D + dP) :
    (∀ φ, Chooser φ → rv n Q A D dP L φ ≤ lv n P D dB φ) ↔ dB ≤ dP := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have := h _ (chooser_min (-(D + dP)))
    have := ban_sym_fails (n := n) (Q := Q) (A := A) hP hc hD hLD hP0 hBD
    linarith
  · intro hdd φ hφ
    exact ban_sym_of_le hP.le hPQ hA hQA hD hB hdd hL hφ

theorem regime_superior_sec :
    (∀ φ, Chooser φ → lv 10000 10 1 (47 / 100) φ ≤ lv 10000 10 1 (3 / 1000) φ) ∧
      lv 10000 10 1 (47 / 100) id < lv 10000 10 1 (3 / 1000) id := by
  refine ⟨fun φ hφ => lv_anti (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) hφ, ?_⟩
  rw [lv_id, lv_id]; norm_num

theorem net_nonpos_of_dread_sym (Lc : Unverifiable.Licence) {k mT mA : ℝ} (hgain : Lc.gain = k * Lc.loss)
    (hdread : Lc.dread = mT * Lc.loss) (hloss : 0 ≤ Lc.loss) (hkm : k * (1 + mA) ≤ 1 + mT)
    (hmat : 0 ≤ Lc.material) :
    Lc.gross + mA * Lc.gain - (Lc.material + Lc.dread) ≤ 0 := by
  unfold Unverifiable.Licence.gross
  rw [hgain, hdread]
  nlinarith [mul_le_mul_of_nonneg_right hkm hloss]

theorem net_pos_of_rates {k mT mA ℓ : ℝ} (hk : 1 < k) (hmT : 0 ≤ mT) (hm : mT ≤ mA) (hℓ : 0 < ℓ) :
    0 < (k * ℓ - ℓ) + mA * (k * ℓ) - mT * ℓ := by
  have : 0 < (k - 1) * (1 + mT) := mul_pos (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ k * ℓ by nlinarith)]

theorem body_line {v K b mT mA : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1) (hK0 : 0 ≤ K) (hb : 0 ≤ 1 + b) (hmT : 0 ≤ mT)
    (hmA0 : 0 ≤ mA) (hmA : mA ≤ 470) (hK : K ≤ (1 + b) / 471) : net v K b mT mA 0 ≤ 0 := by
  unfold net
  have h1 : 471 * K ≤ 1 + b := by rw [le_div_iff₀ (by norm_num)] at hK; linarith
  have h2 : (1 + mA) * (v * K) ≤ 471 * K := by
    have : v * K ≤ K := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 1 + mA by linarith)]
  nlinarith [mul_nonneg hmT hb]

theorem body_line_exact {K b : ℝ} (hK : (1 + b) / 471 < K) : 0 < net 1 K b 0 470 0 := by
  unfold net
  rw [div_lt_iff₀ (by norm_num)] at hK
  linarith

end Lex.SecDread
