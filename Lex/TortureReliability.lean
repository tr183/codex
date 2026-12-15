import Lex.DreadSym
import Lex.SecondGrounds

namespace Lex.TortureReliability

open Lex.DreadSym

def netF (v K b mT mA B f φ c : ℝ) : ℝ :=
  (1 + mA) * (K * (v - f * φ)) + B - (1 + mT) * (1 + b) - f * c

theorem netF_eq (v K b mT mA B f φ c : ℝ) :
    netF v K b mT mA B f φ c = net v K b mT mA B - (1 + mA) * (f * φ) * K - f * c := by
  unfold netF net; ring

theorem netF_le_net {v K b mT mA B f φ c : ℝ} (hmA : 0 ≤ 1 + mA) (hf : 0 ≤ f) (hφ : 0 ≤ φ) (hK : 0 ≤ K)
    (hc : 0 ≤ c) : netF v K b mT mA B f φ c ≤ net v K b mT mA B := by
  rw [netF_eq]
  have h1 : 0 ≤ (1 + mA) * (f * φ) * K := mul_nonneg (mul_nonneg hmA (mul_nonneg hf hφ)) hK
  have h2 : 0 ≤ f * c := mul_nonneg hf hc
  linarith

theorem ban_kept {v K b mT mA B f φ c : ℝ} (hmA : 0 ≤ 1 + mA) (hf : 0 ≤ f) (hφ : 0 ≤ φ) (hK : 0 ≤ K)
    (hc : 0 ≤ c) (h : net v K b mT mA B ≤ 0) : netF v K b mT mA B f φ c ≤ 0 :=
  (netF_le_net hmA hf hφ hK hc).trans h

theorem netF_pos_iff {v K b mT mA B f φ c : ℝ} (hK : 0 < K) (hmA : 0 ≤ mA) :
    0 < netF v K b mT mA B f φ c ↔
      ((1 + mT) * (1 + b) - B + f * c) / ((1 + mA) * K) < v - f * φ := by
  have h : 0 < (1 + mA) * K := mul_pos (by linarith) hK
  rw [div_lt_iff₀ h]; unfold netF; constructor <;> intro h' <;> nlinarith

theorem ban_every_stake {v K b mT mA B f φ c : ℝ} (hmA : 0 ≤ 1 + mA) (hK : 0 ≤ K) (hv : v ≤ f * φ)
    (hB : B ≤ (1 + mT) * (1 + b) + f * c) : netF v K b mT mA B f φ c ≤ 0 := by
  unfold netF
  have : (1 + mA) * (K * (v - f * φ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hmA (mul_nonpos_of_nonneg_of_nonpos hK (by linarith))
  linarith

theorem ban_all_stakes_iff {v b mT mA B f φ c : ℝ} (hmA : 0 ≤ mA)
    (hB : B ≤ (1 + mT) * (1 + b) + f * c) :
    (∀ K, 0 < K → netF v K b mT mA B f φ c ≤ 0) ↔ v ≤ f * φ := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    set a := (1 + mA) * (v - f * φ) with ha
    have ha0 : 0 < a := mul_pos (by linarith) (by linarith)
    set X := (1 + mT) * (1 + b) - B + f * c with hX
    have hK : 0 < |X| / a + 1 := by positivity
    have hneg := h (|X| / a + 1) hK
    have heq : netF v (|X| / a + 1) b mT mA B f φ c = a * (|X| / a + 1) - X := by
      unfold netF; rw [ha, hX]; ring
    have hmul : a * (|X| / a + 1) = |X| + a := by field_simp
    have hle : X ≤ |X| := le_abs_self X
    rw [heq, hmul] at hneg
    linarith
  · intro hv K hK
    exact ban_every_stake (by linarith) hK.le hv hB

theorem netF_mono {v v' K b mT mA B f f' φ φ' c : ℝ} (hmA : 0 ≤ 1 + mA) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hv : v ≤ v') (hf : f' ≤ f) (hf' : 0 ≤ f') (hφ : φ' ≤ φ) (hφ' : 0 ≤ φ') :
    netF v K b mT mA B f φ c ≤ netF v' K b mT mA B f' φ' c := by
  unfold netF
  have hfφ : f' * φ' ≤ f * φ :=
    mul_le_mul hf hφ hφ' (le_trans hf' hf)
  have h1 : K * (v - f * φ) ≤ K * (v' - f' * φ') := mul_le_mul_of_nonneg_left (by linarith) hK
  have h2 := mul_le_mul_of_nonneg_left h1 hmA
  have h3 : f' * c ≤ f * c := mul_le_mul_of_nonneg_right hf hc
  linarith

theorem band_ban_iff {vtop flo fhi φlo φhi K b mT mA B c : ℝ} (hmA : 0 ≤ 1 + mA) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hv : 0 ≤ vtop) (hflo : 0 ≤ flo) (hf : flo ≤ fhi) (hφlo : 0 ≤ φlo) (hφ : φlo ≤ φhi) :
    (∀ v f φ, 0 ≤ v → v ≤ vtop → flo ≤ f → f ≤ fhi → φlo ≤ φ → φ ≤ φhi → netF v K b mT mA B f φ c ≤ 0) ↔
      netF vtop K b mT mA B flo φlo c ≤ 0 := by
  constructor
  · intro h; exact h vtop flo φlo hv le_rfl le_rfl hf le_rfl hφ
  · intro h v f φ _ hv' hf1 _ hφ1 _
    exact (netF_mono hmA hK hc hv' hf1 hflo hφ1 hφlo).trans h

theorem floor_zero (v K b mT mA B f : ℝ) : netF v K b mT mA B f 0 0 = net v K b mT mA B := by
  unfold netF net; ring

theorem ban_every_stake_example (K : ℝ) (hK : 0 ≤ K) :
    netF (77 / 1000) K 0 0 440 0 (2 / 10) (4 / 10) 0 ≤ 0 :=
  ban_every_stake (by norm_num) hK (by norm_num) (by norm_num)

theorem floor_zero_example : 0 < netF (77 / 1000) 1 0 0 440 0 (2 / 10) 0 0 := by
  unfold netF; norm_num

open Lex.Unverifiable in

theorem substitute_of_yields {n V E h D d pC fC pN fN φ : ℝ} (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hyN1 : pN - fN * φ ≤ 1) (hy : pC - fC * φ ≤ pN - fN * φ)
    (hVU : V + E * (1 - (pC - fC * φ)) ≤ n) (hh : 0 ≤ h) (hD : 0 ≤ D) (hd : 0 ≤ d) {g : ℝ → ℝ}
    (hg : Chooser g) :
    glv n V (E * (1 - (pC - fC * φ))) h D d g ≤ glv n 0 (E * (1 - (pN - fN * φ))) h D 0 g := by
  refine SecondGrounds.substitute_ban hV (mul_nonneg hE (by linarith)) ?_ hVU hh hD hd hg
  exact mul_le_mul_of_nonneg_left (by linarith) hE

open Lex.Unverifiable in

theorem substitute_split :
    glv 100 0 (100 * (1 - 0)) 1 1 0 id < glv 100 1 (100 * (1 - (1 / 2 - 0 * 0))) 1 1 0 id := by
  unfold glv; norm_num

end Lex.TortureReliability
