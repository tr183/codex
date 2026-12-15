import Lex.OneOffKilling

namespace Lex.DreadSym

open Lex.OneOffKilling

theorem util_sym_iff (n P Q D dB dP : ℝ) :
    lv n P D dB id < lv n Q D dP id ↔ n * (dP - dB) < (P - Q) * D := by
  rw [lv_id, lv_id]; constructor <;> intro h <;> nlinarith

theorem cautious_val {n Q D d : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D) :
    lv n Q D d (fun z => min z (-D)) = -(n * D) - Q * d := by
  simp only [lv]
  rw [min_eq_left (by linarith : -(D + d) ≤ -D), min_eq_right (by linarith : -D ≤ -d)]
  ring

theorem cautious_sym_iff {n P Q D dB dP : ℝ} (hB : 0 ≤ dB) (hBD : dB ≤ D) (hP : 0 ≤ dP) (hPD : dP ≤ D) :
    lv n Q D dP (fun z => min z (-D)) < lv n P D dB (fun z => min z (-D)) ↔ P * dB < Q * dP := by
  rw [cautious_val hP hPD, cautious_val hB hBD]; constructor <;> intro h <;> linarith

theorem ban_all_sym {n P Q D dB dP : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (hPQ : P ≤ Q) (hQn : Q ≤ n)
    (hB : 0 ≤ dB) (hdd : dB ≤ dP) {φ : ℝ → ℝ} (hφ : Chooser φ) : lv n Q D dP φ ≤ lv n P D dB φ :=
  lv_anti hP hPQ hQn hD hB hdd hφ

theorem perm_superior_sym {n P Q D dB dP : ℝ} (hD : 0 < D) (hQ : 0 ≤ Q) (hQP : Q < P) (hPn : P ≤ n)
    (hdP : 0 ≤ dP) (hdd : dP ≤ dB) : LSup (lv n Q D dP) (lv n P D dB) :=
  ⟨fun _ hφ => lv_anti hQ hQP.le hPn hD.le hdP hdd hφ, id, chooser_id,
    lv_id_lt hD hQP.le hdd (by linarith) (Or.inl hQP)⟩

theorem util_prefers_more_deaths : lv 10 1 1 (1 / 2) id < lv 10 2 1 (3 / 10) id := by
  rw [lv_id, lv_id]; norm_num

def net (v K b mT mA B : ℝ) : ℝ := (1 + mA) * (v * K) + B - (1 + mT) * (1 + b)

theorem net_pos_iff {v K b mT mA B : ℝ} (hK : 0 < K) (hmA : 0 ≤ mA) :
    0 < net v K b mT mA B ↔ ((1 + mT) * (1 + b) - B) / ((1 + mA) * K) < v := by
  have h : 0 < (1 + mA) * K := mul_pos (by linarith) hK
  rw [div_lt_iff₀ h]; unfold net; constructor <;> intro h' <;> nlinarith

theorem net_equal_rates (v K b m : ℝ) (hm : 0 ≤ m) : 0 < net v K b m m 0 ↔ 1 + b < v * K := by
  have h1 : 0 < 1 + m := by linarith
  unfold net
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc h1.le]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h h1]

theorem nvmc_ban_of_rates {v K b mT mA B : ℝ} (hb : 0 ≤ 1 + b) (hmA : 0 ≤ mA) (hm : mA ≤ mT) (hB : B ≤ 0)
    (hnv : v * K ≤ 1 + b) : net v K b mT mA B ≤ 0 := by
  unfold net
  nlinarith [mul_le_mul_of_nonneg_left hnv (show 0 ≤ 1 + mA by linarith), mul_le_mul_of_nonneg_right hm hb]

theorem nvmc_top_net {v K b mT mA B : ℝ} (htop : v * K = 1 + b) :
    net v K b mT mA B = (mA - mT) * (1 + b) + B := by
  unfold net; rw [htop]; ring

end Lex.DreadSym
