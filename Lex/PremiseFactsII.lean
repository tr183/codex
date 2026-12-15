import Lex.PremiseFacts
import Lex.Catastrophe
import Lex.HybridRisk

open Finset Filter

namespace Lex.PremiseFactsII

open Lex.Concentration (lv)

theorem concave_mix_mul {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {a b x : ℝ} (hab : a < b) (hax : a ≤ x)
    (hxb : x ≤ b) : (b - x) * φ a + (x - a) * φ b ≤ (b - a) * φ x := by
  have hd : 0 < b - a := by linarith
  set t := (x - a) / (b - a) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
  have h := hφ.2 (Set.mem_univ a) (Set.mem_univ b) (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul] at h
  have hx : (1 - t) * a + t * b = x := by
    rw [ht]; field_simp; ring
  rw [hx] at h
  have e1 : (b - x) = (b - a) * (1 - t) := by rw [ht]; field_simp; ring
  have e2 : (x - a) = (b - a) * t := by rw [ht]; field_simp
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left h hd.le]

theorem concave_increments {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) :
    φ a + φ (b + c) ≤ φ (a + c) + φ b := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · linarith
  have hlt : a < b + c := by linarith
  have m1 := concave_mix_mul hφ hlt (by linarith : a ≤ a + c) (by linarith : a + c ≤ b + c)
  have m2 := concave_mix_mul hφ hlt hab (by linarith : b ≤ b + c)
  have key : (b + c - a) * (φ a + φ (b + c)) ≤ (b + c - a) * (φ (a + c) + φ b) := by
    have e1 : b + c - (a + c) = b - a := by ring
    have e2 : a + c - a = c := by ring
    have e3 : b + c - b = c := by ring
    rw [e1, e2] at m1
    rw [e3] at m2
    nlinarith
  exact le_of_mul_le_mul_left key (by linarith)

theorem progressive_le {φ : ℝ → ℝ} (hφ : Chooser φ) {w₁ w₂ a₁ a₂ b₁ b₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (h1 : a₁ ≤ b₁) (h1' : b₁ ≤ a₂) (h2 : a₁ ≤ b₂) (hmean : w₁ * a₁ + w₂ * a₂ ≤ w₁ * b₁ + w₂ * b₂) :
    w₁ * φ a₁ + w₂ * φ a₂ ≤ w₁ * φ b₁ + w₂ * φ b₂ := by
  rcases le_or_gt a₂ b₂ with hb | hb
  · nlinarith [mul_le_mul_of_nonneg_left (hφ.1 h1) hw₁, mul_le_mul_of_nonneg_left (hφ.1 hb) hw₂]
  have ha : a₁ < a₂ := lt_of_le_of_lt h2 hb
  have m1 := concave_mix_mul hφ.2 ha h1 h1'
  have m2 := concave_mix_mul hφ.2 ha h2 hb.le
  have hφ12 : φ a₁ ≤ φ a₂ := hφ.1 ha.le
  have hK : 0 ≤ w₁ * (b₁ - a₁) + w₂ * (b₂ - a₂) := by linarith
  have key : (a₂ - a₁) * (w₁ * φ a₁ + w₂ * φ a₂) ≤ (a₂ - a₁) * (w₁ * φ b₁ + w₂ * φ b₂) := by
    nlinarith [mul_le_mul_of_nonneg_left m1 hw₁, mul_le_mul_of_nonneg_left m2 hw₂,
      mul_nonneg hK (sub_nonneg.2 hφ12)]
  exact le_of_mul_le_mul_left key (by linarith)

theorem every_iff_util {wP wV βP βV KF KL e : ℝ} (hwP : 0 ≤ wP) (hwV : 0 ≤ wV) (he : e ≤ KF)
    (hP : βP - e ≤ βV) (hV : βP - KF ≤ βV - KL) :
    (∀ φ, Chooser φ → wP * φ (βP - KF) + wV * φ βV ≤ wP * φ (βP - e) + wV * φ (βV - KL)) ↔
      wP * (βP - KF) + wV * βV ≤ wP * (βP - e) + wV * (βV - KL) := by
  constructor
  · intro h; simpa using h id chooser_id
  · intro hu φ hφ
    exact progressive_le hφ hwP hwV (by linarith) hP hV hu

theorem util_liability_iff {wP wV βP βV KF KL e : ℝ} :
    wP * (βP - KF) + wV * βV ≤ wP * (βP - e) + wV * (βV - KL) ↔ wV * KL + wP * e ≤ wP * KF := by
  constructor <;> intro h <;> linarith

theorem cautious_prefers_liability {wP wV βP βV KF KL e : ℝ} (hwP : 0 < wP) (he : e < KF)
    (hV : βP - e ≤ βV - KL) (hKL : 0 ≤ KL) :
    wP * min (βP - KF) (βP - e) + wV * min βV (βP - e) <
      wP * min (βP - e) (βP - e) + wV * min (βV - KL) (βP - e) := by
  rw [min_eq_left (by linarith), min_eq_right (by linarith), min_self, min_eq_right hV]
  nlinarith

theorem liability_split :
    (1 / 2 * id (0 : ℝ) + 1 / 2 * id (10 - 3 / 2 : ℝ) < 1 / 2 * id (0 - 1 : ℝ) + 1 / 2 * id (10 : ℝ)) ∧
      (1 / 2 * min (0 - 1 : ℝ) 0 + 1 / 2 * min (10 : ℝ) 0 < 1 / 2 * min (0 : ℝ) 0 + 1 / 2 * min (10 - 3 / 2 : ℝ) 0) := by
  constructor
  · simp only [id]; norm_num
  · rw [min_eq_left (by norm_num), min_eq_right (by norm_num), min_self, min_eq_right (by norm_num)]
    norm_num

theorem liability_every_chooser {wP wV βP βV KF KL e : ℝ} (hwP : 0 ≤ wP) (hwV : 0 ≤ wV) (he : e ≤ KF)
    (hP : βP - e ≤ βV) (hV : βP - KF ≤ βV - KL) (hcost : wV * KL + wP * e ≤ wP * KF) {φ : ℝ → ℝ}
    (hφ : Chooser φ) : wP * φ (βP - KF) + wV * φ βV ≤ wP * φ (βP - e) + wV * φ (βV - KL) :=
  (every_iff_util hwP hwV he hP hV).2 (util_liability_iff.2 hcost) φ hφ

section Exposure

open Classical

variable {W : World} {C : Contract W}

theorem expost_tie {e e' : C.State → W.Being → Prop} {l l' : C.Law} {g w : ℝ}
    (hl : ∀ s b, C.welfare l s b = if e s b then w else g) (hl' : ∀ s b, C.welfare l' s b = if e' s b then w else g)
    (hm : 0 < Contract.mass C) (T : ℕ) (hS : 0 < ∑ b ∈ W.upto T, C.chance b)
    (hmean : ∑ b ∈ W.upto T, C.chance b * PremiseFacts.expChance e b =
      ∑ b ∈ W.upto T, C.chance b * PremiseFacts.expChance e' b) (φ : ℝ → ℝ) :
    C.value T φ l = C.value T φ l' := by
  rw [PremiseFacts.value_eq_mean hl hm T hS, PremiseFacts.value_eq_mean hl' hm T hS, hmean]

end Exposure

theorem concentrate_on_worse_le {φ : ℝ → ℝ} (hφ : Chooser φ) {wx wy x y d px py ux uy m : ℝ} (hxy : x ≤ y)
    (hd : 0 ≤ d) (hm : 0 ≤ m) (hx : wx * (ux - px) = m) (hy : wy * (py - uy) = m) :
    wx * lv φ ux x (x - d) + wy * lv φ uy y (y - d) ≤ wx * lv φ px x (x - d) + wy * lv φ py y (y - d) := by
  have hinc := concave_increments hφ.2 (show x - d ≤ y - d by linarith) hd
  simp only [sub_add_cancel] at hinc
  unfold lv
  have e : wx * ((1 - ux) * φ x + ux * φ (x - d)) + wy * ((1 - uy) * φ y + uy * φ (y - d)) -
      (wx * ((1 - px) * φ x + px * φ (x - d)) + wy * ((1 - py) * φ y + py * φ (y - d))) =
      m * ((φ (x - d) - φ x) - (φ (y - d) - φ y)) := by
    have : wy * (uy - py) = - m := by linarith
    linear_combination (φ (x - d) - φ x) * hx + (φ (y - d) - φ y) * this
  nlinarith [mul_nonneg hm (show 0 ≤ (φ x - φ (x - d)) - (φ y - φ (y - d)) by linarith)]

section ExAnte

open Classical HybridRisk

variable {W : World} {C : Contract W}

theorem ex_eq_lv {e : C.State → W.Being → Prop} {l : C.Law} {g w : ℝ}
    (hl : ∀ s b, C.welfare l s b = if e s b then w else g) (hP : ∑ s ∈ C.states, C.prob s = 1) (b : W.Being) :
    ex C (C.welfare l) b = lv id (PremiseFacts.expChance e b) g w := by
  have hm : 0 < Contract.mass C := by
    have : Contract.mass C = ∑ s ∈ C.states, C.prob s := rfl
    rw [this, hP]; exact one_pos
  have h := PremiseFacts.expect_eq_exposure (g := fun _ => g) (w := fun _ => w) hl hm id b
  have hM : Contract.mass C = 1 := hP
  rw [hM, one_mul] at h
  rw [← h]
  unfold ex Contract.expect
  rfl

theorem spread_prefersH {ec es : C.State → W.Being → Prop} {lc ls : C.Law} {g w p : ℝ}
    (hc : ∀ s b, C.welfare lc s b = if ec s b then w else g) (hs : ∀ s b, C.welfare ls s b = if es s b then w else g)
    (hP : ∑ s ∈ C.states, C.prob s = 1) (hu : ∀ b, PremiseFacts.expChance es b = p)
    (hmean : ∀ T, ∑ b ∈ W.upto T, C.chance b * PremiseFacts.expChance ec b = (∑ b ∈ W.upto T, C.chance b) * p) :
    PrefersH C (fun _ => True) (C.welfare ls) (C.welfare lc) := by
  refine Filter.Eventually.of_forall fun T φ hφ => ?_
  unfold valueH pos
  simp only [ite_true]
  have hS : ∀ b ∈ W.upto T, ex C (C.welfare ls) b = lv id p g w := fun b _ => by rw [ex_eq_lv hs hP, hu]
  have hS' : ∑ b ∈ W.upto T, C.chance b * φ (ex C (C.welfare ls) b) =
      ∑ b ∈ W.upto T, C.chance b * φ (lv id p g w) :=
    Finset.sum_congr rfl fun b hb => by rw [hS b hb]
  rw [hS']
  rcases (W.upto T).eq_empty_or_nonempty with hE | hne
  · simp [hE]
  set S := ∑ b ∈ W.upto T, C.chance b with hSdef
  have hSpos : 0 < S := Finset.sum_pos (fun b _ => C.chance_pos b) hne
  have hw : ∀ b ∈ W.upto T, 0 ≤ C.chance b / S := fun b _ => div_nonneg (C.chance_pos b).le hSpos.le
  have h1 : ∑ b ∈ W.upto T, C.chance b / S = 1 := by rw [← Finset.sum_div, div_self hSpos.ne']
  have hmeanx : ∑ b ∈ W.upto T, C.chance b / S * ex C (C.welfare lc) b ≤ lv id p g w := by
    have : ∑ b ∈ W.upto T, C.chance b / S * ex C (C.welfare lc) b =
        (∑ b ∈ W.upto T, C.chance b * lv id (PremiseFacts.expChance ec b) g w) / S := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => by rw [ex_eq_lv hc hP]; ring
    rw [this]
    have hlin : ∑ b ∈ W.upto T, C.chance b * lv id (PremiseFacts.expChance ec b) g w =
        S * g + (w - g) * ∑ b ∈ W.upto T, C.chance b * PremiseFacts.expChance ec b := by
      unfold lv; simp only [id]
      rw [hSdef, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hlin, hmean T, ← hSdef]
    unfold lv; simp only [id]
    rw [div_le_iff₀ hSpos]
    nlinarith
  have hj := PremiseFacts.sure_ge_lottery hφ hw h1 hmeanx
  have hL : ∑ b ∈ W.upto T, C.chance b * φ (ex C (C.welfare lc) b) =
      S * ∑ b ∈ W.upto T, C.chance b / S * φ (ex C (C.welfare lc) b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by field_simp
  have hR : ∑ b ∈ W.upto T, C.chance b * φ (lv id p g w) = S * φ (lv id p g w) := by
    rw [hSdef, Finset.sum_mul]
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left hj hSpos.le

end ExAnte

theorem spread_strict_example :
    1 / 2 * min (0 : ℝ) (1 / 2) + 1 / 2 * min (1 : ℝ) (1 / 2) < min (1 / 2 : ℝ) (1 / 2) ∧
      Chooser (fun x : ℝ => min x (1 / 2)) := by
  refine ⟨?_, chooser_min _⟩
  rw [min_eq_left (by norm_num), min_eq_right (by norm_num), min_self]
  norm_num

theorem majority_worse_of_gt {c : ℝ} (h0 : 1 / 2 < c) (h1 : c < 1) : c < 3 * c ^ 2 - 2 * c ^ 3 := by
  have key : 3 * c ^ 2 - 2 * c ^ 3 - c = c * (1 - c) * (2 * c - 1) := by ring
  have : 0 < c * (1 - c) * (2 * c - 1) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith

theorem independent_check_safer {q c : ℝ} (hq : q < 1 / 2) (h0 : 1 / 2 < c) (h1 : c < 1) :
    q < 3 * c ^ 2 - 2 * c ^ 3 := by
  have := majority_worse_of_gt h0 h1
  linarith

theorem unanimity_safer {c : ℝ} (h0 : 0 < c) (h1 : c < 1) {m : ℕ} (hm : 2 ≤ m) : c ^ m < c := by
  have := pow_lt_pow_right_of_lt_one₀ h0 h1 (show 1 < m by omega)
  simpa using this

theorem mixed_concurrence_le {c ρ : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (_hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    ρ * c + (1 - ρ) * c ^ m ≤ c := by
  have : c ^ m ≤ c := by
    calc c ^ m ≤ c ^ 1 := pow_le_pow_of_le_one h0 h1 hm
      _ = c := pow_one c
  nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 - ρ)]

theorem mixed_concurrence_one (c : ℝ) (m : ℕ) : 1 * c + (1 - 1) * c ^ m = c := by ring

namespace Ratio

open Catastrophe
open Concentration (optSet mem_optSet lowCap_mem highCap_mem)

noncomputable def runMax (c : ℕ → ℝ) (n : ℕ) : ℝ := (range (n + 1)).sup' nonempty_range_add_one c

theorem le_runMax (c : ℕ → ℝ) (n : ℕ) : c n ≤ runMax c n :=
  Finset.le_sup' c (Finset.mem_range.2 (Nat.lt_succ_self n))

theorem runMax_mono (c : ℕ → ℝ) : Monotone (runMax c) := fun _ _ h =>
  Finset.sup'_mono c (Finset.range_subset_range.2 (Nat.succ_le_succ h)) nonempty_range_add_one

theorem runMax_le {c : ℕ → ℝ} {ρ : ℝ} (hρ : ∀ k n, k ≤ n → c k ≤ ρ * c n) (n : ℕ) : runMax c n ≤ ρ * c n :=
  Finset.sup'_le _ _ fun k hk => hρ k n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))

theorem safe_bound_ratio {c q : ℕ → ℝ} {p ρ : ℝ} (hc : ∀ n, 0 ≤ c n) (hρ : ∀ k n, k ≤ n → c k ≤ ρ * c n)
    (hp : 0 < p) (hp1 : p ≤ 1) (hq1 : ∀ n, q n ≤ 1) (hr : ∀ n, 1 - q n ≤ (1 - p) ^ (n + 1)) (T : ℕ) :
    p * ((T : ℝ) + 1) * safe c q T ≤ ρ * (1 - p) * mass c T := by
  have he : ∀ n, 0 ≤ runMax c n := fun n => (hc n).trans (le_runMax c n)
  have hb := safe_bound he (runMax_mono c) hp hp1 hr T
  have hs : safe c q T ≤ safe (runMax c) q T :=
    Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (le_runMax c n) (by linarith [hq1 n])
  have hM : mass (runMax c) T ≤ ρ * mass c T := by
    unfold mass; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ => runMax_le hρ n
  have hpT : 0 ≤ p * ((T : ℝ) + 1) := by positivity
  calc p * ((T : ℝ) + 1) * safe c q T ≤ p * ((T : ℝ) + 1) * safe (runMax c) q T :=
        mul_le_mul_of_nonneg_left hs hpT
    _ ≤ (1 - p) * mass (runMax c) T := hb
    _ ≤ (1 - p) * (ρ * mass c T) := mul_le_mul_of_nonneg_left hM (by linarith)
    _ = ρ * (1 - p) * mass c T := by ring

theorem util_strict_at_horizon_ratio {c q : ℕ → ℝ} {p ρ : ℝ} {G H : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (hc : ∀ n, 0 ≤ c n) (hρ : ∀ k n, k ≤ n → c k ≤ ρ * c n) (hρ1 : 1 ≤ ρ) (hc0 : 0 < c 0) (hp : 0 < p)
    (hp1 : p ≤ 1) (hq1 : ∀ n, q n ≤ 1) (hr : ∀ n, 1 - q n ≤ (1 - p) ^ (n + 1))
    (hT : StrictAntiOn (fun x => G x - H x) (S : Set ℝ)) {T : ℕ} (hN : ρ * Nstar p G H S hS < T + 1) :
    ∀ x ∈ S, x ≠ S.min' hS → safe c q T * G x + exposed c q T * (G x - H x) <
      safe c q T * G (S.min' hS) + exposed c q T * (G (S.min' hS) - H (S.min' hS)) := by
  intro x hx hxm
  set m := S.min' hS with hm_def
  have hm : m ∈ S := Finset.min'_mem S hS
  have hmx : m < x := lt_of_le_of_ne (Finset.min'_le S x hx) (Ne.symm hxm)
  have hgap : 0 < gap G H m x := by
    have := hT (Finset.mem_coe.2 hm) (Finset.mem_coe.2 hx) hmx
    simp only at this
    unfold gap; linarith
  have hρ0 : 0 < ρ := by linarith
  have hthr : ρ * threshold p G H m x < T + 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Finset.le_sup' _ hx) hρ0.le) hN
  have h1 : ρ * ((1 - p) * (H x - H m)) < (T + 1) * (p * gap G H m x) := by
    have hpg : 0 < p * gap G H m x := mul_pos hp hgap
    unfold threshold at hthr
    rw [mul_div_assoc', div_lt_iff₀ hpg] at hthr
    linarith
  have hb := safe_bound_ratio hc hρ hp hp1 hq1 hr T
  have hM := mass_pos hc hc0 T
  have hR0 := safe_nonneg hc hq1 T
  have key : safe c q T * (H x - H m) < mass c T * gap G H m x := by
    rcases le_or_gt (H x - H m) 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hR0 h, mul_pos hM hgap]
    · have hpT : 0 < p * ((T : ℝ) + 1) := by positivity
      have e1 : p * ((T : ℝ) + 1) * (safe c q T * (H x - H m)) ≤ ρ * (1 - p) * mass c T * (H x - H m) := by
        have := mul_le_mul_of_nonneg_right hb h.le
        linarith
      have e2 : ρ * (1 - p) * mass c T * (H x - H m) < p * ((T : ℝ) + 1) * (mass c T * gap G H m x) := by
        have := mul_lt_mul_of_pos_left h1 hM
        nlinarith
      exact lt_of_mul_lt_mul_left (e1.trans_lt e2) hpT.le
  have hE : exposed c q T = mass c T - safe c q T := by linarith [safe_add_exposed c q T]
  rw [hE]
  unfold gap at key
  nlinarith

theorem cautious_at_horizon_ratio {φ : ℝ → ℝ} (hφ : Chooser φ) {c q : ℕ → ℝ} {p ρ : ℝ} {G H : ℝ → ℝ}
    {S : Finset ℝ} (hS : S.Nonempty) (hc : ∀ n, 0 ≤ c n) (hρ : ∀ k n, k ≤ n → c k ≤ ρ * c n) (hρ1 : 1 ≤ ρ)
    (hc0 : 0 < c 0) (hp : 0 < p) (hp1 : p ≤ 1) (hq1 : ∀ n, q n ≤ 1) (hr : ∀ n, 1 - q n ≤ (1 - p) ^ (n + 1))
    (hH : ∀ x ∈ S, 0 ≤ H x) (hT : StrictAntiOn (fun x => G x - H x) (S : Set ℝ)) {T : ℕ}
    (hN : ⌈ρ * Nstar p G H S hS⌉₊ ≤ T) :
    lowCapAt φ c q G H S hS T = S.min' hS := by
  have hN' : ρ * Nstar p G H S hS < T + 1 := lt_of_ceil_le hN
  have hutil := util_strict_at_horizon_ratio hS hc hρ hρ1 hc0 hp hp1 hq1 hr hT hN'
  set m := S.min' hS with hm_def
  have hm : m ∈ S := Finset.min'_mem S hS
  have hq0 : ∀ n, 0 ≤ q n := fun n => hp.le.trans (q_ge hr hp.le hp1 n)
  have hopt : m ∈ optSet (genValue φ c q G H T) S := by
    refine mem_optSet.2 ⟨hm, fun y hy => ?_⟩
    rw [genValue_eq, genValue_eq]
    rcases eq_or_ne y m with rfl | hym
    · exact le_rfl
    · have hmy : m < y := lt_of_le_of_ne (Finset.min'_le S y hy) (Ne.symm hym)
      have hw := hT (Finset.mem_coe.2 hm) (Finset.mem_coe.2 hy) hmy
      simp only at hw
      exact follows_util hφ (safe_nonneg hc hq1 T) (exposed_nonneg hc hq0 T) (by linarith [hH m hm]) hw
        (hutil y hy hym).le
  exact le_antisymm (Concentration.lowCap_le hopt) (Finset.min'_le S _ (mem_optSet.1 (lowCap_mem _ S hS)).1)

theorem utilCapAt_eq_min_ratio {c q : ℕ → ℝ} {p ρ : ℝ} {G H : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (hc : ∀ n, 0 ≤ c n) (hρ : ∀ k n, k ≤ n → c k ≤ ρ * c n) (hρ1 : 1 ≤ ρ) (hc0 : 0 < c 0) (hp : 0 < p)
    (hp1 : p ≤ 1) (hq1 : ∀ n, q n ≤ 1) (hr : ∀ n, 1 - q n ≤ (1 - p) ^ (n + 1)) (hH : ∀ x ∈ S, 0 ≤ H x)
    (hT : StrictAntiOn (fun x => G x - H x) (S : Set ℝ)) {T : ℕ} (hN : ⌈ρ * Nstar p G H S hS⌉₊ ≤ T) :
    utilCapAt c q G H S hS T = S.min' hS := by
  have hN' : ρ * Nstar p G H S hS < T + 1 := lt_of_ceil_le hN
  have hutil := util_strict_at_horizon_ratio hS hc hρ hρ1 hc0 hp hp1 hq1 hr hT hN'
  set m := S.min' hS with hm_def
  have hm : m ∈ S := Finset.min'_mem S hS
  have hq0 : ∀ n, 0 ≤ q n := fun n => hp.le.trans (q_ge hr hp.le hp1 n)
  have hE : 0 < exposed c q T :=
    lt_of_lt_of_le (mul_pos hc0 (hp.trans_le (q_ge hr hp.le hp1 0)))
      (Finset.single_le_sum (f := fun n => c n * q n) (fun n _ => mul_nonneg (hc n) (hq0 n))
        (Finset.mem_range.2 (Nat.succ_pos T)))
  have hlt : ∀ y ∈ S, y ≠ m → genValue id c q G H T y < genValue id c q G H T m := by
    intro y hy hym
    rw [genValue_eq, genValue_eq]
    have hmy : m < y := lt_of_le_of_ne (Finset.min'_le S y hy) (Ne.symm hym)
    have hw := hT (Finset.mem_coe.2 hm) (Finset.mem_coe.2 hy) hmy
    simp only at hw
    exact follows_util_strict chooser_id strictMono_id (safe_nonneg hc hq1 T) hE (by linarith [hH m hm]) hw
      (hutil y hy hym)
  have hset : optSet (genValue id c q G H T) S = {m} := by
    ext y
    rw [mem_optSet, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, h⟩
      by_contra hym
      exact absurd (h m hm) (not_le.2 (hlt y hy hym))
    · rintro rfl
      refine ⟨hm, fun z hz => ?_⟩
      rcases eq_or_ne z m with rfl | hzm
      · exact le_rfl
      · exact (hlt z hz hzm).le
  have := highCap_mem (genValue id c q G H T) S hS
  unfold utilCapAt highCapAt
  rw [hset, Finset.mem_singleton] at this
  exact this

end Ratio

section Bridge

open Catastrophe Ratio

variable {W : World}

structure BoundedShrink (C : Contract W) (ρ : ℝ) : Prop where
  present : 0 < genW C 0
  one_le : 1 ≤ ρ
  bound : ∀ k n, k ≤ n → genW C k ≤ ρ * genW C n

theorem BoundedShrink.of_nonShrinking {C : Contract W} (h : NonShrinking C) : BoundedShrink C 1 :=
  ⟨h.present, le_rfl, fun k n hkn => by rw [one_mul]; exact h.mono hkn⟩

theorem BoundedShrink.continues {C : Contract W} {ρ : ℝ} (h : BoundedShrink C ρ) : Contract.Continues C := by
  unfold Contract.Continues
  have hρ0 : 0 < ρ := by linarith [h.one_le]
  have hle : ∀ T : ℕ, (T : ℝ) * (genW C 0 / ρ) ≤ ∑ b ∈ W.upto T, C.chance b := by
    intro T
    rw [← mass_genW, mass]
    have hlow : ∀ n, genW C 0 / ρ ≤ genW C n := fun n => by
      rw [div_le_iff₀ hρ0, mul_comm]; exact h.bound 0 n (Nat.zero_le n)
    have hp : 0 < genW C 0 / ρ := div_pos h.present hρ0
    calc (T : ℝ) * (genW C 0 / ρ) ≤ ((T : ℝ) + 1) * (genW C 0 / ρ) := by nlinarith
      _ = ∑ _n ∈ range (T + 1), genW C 0 / ρ := by simp [Finset.sum_const, Finset.card_range]
      _ ≤ ∑ n ∈ range (T + 1), genW C n := Finset.sum_le_sum fun n _ => hlow n
  refine Filter.tendsto_atTop_mono hle ?_
  exact Filter.Tendsto.atTop_mul_const (div_pos h.present hρ0) tendsto_natCast_atTop_atTop

variable {C : Contract W} {Z : Hazard C}

theorem capAt_eq_min_ratio (K : CatLaws Z) {p ρ : ℝ} (hA : Accumulates Z p) (hN : BoundedShrink C ρ) (hT : Worse K)
    {T : ℕ} (hNT : ⌈ρ * Nstar p K.gain K.harm K.grid K.grid_nonempty⌉₊ ≤ T) :
    K.capAt T = K.grid.min' K.grid_nonempty := by
  rw [K.capAt_eq]
  exact utilCapAt_eq_min_ratio _ (genW_nonneg C) hN.bound hN.one_le hN.present hA.p_pos hA.p_le
    (fun n => (Z.q_mem n).2) hA.bound hT.harm_nonneg hT.strict hNT

theorem lowCapV_eq_min_ratio (K : CatLaws Z) {φ : ℝ → ℝ} (hφ : Chooser φ) {p ρ : ℝ} (hA : Accumulates Z p)
    (hN : BoundedShrink C ρ) (hT : Worse K) {T : ℕ}
    (hNT : ⌈ρ * Nstar p K.gain K.harm K.grid K.grid_nonempty⌉₊ ≤ T) :
    K.lowCapV φ T = K.grid.min' K.grid_nonempty := by
  rw [K.lowCapV_eq]
  exact cautious_at_horizon_ratio hφ _ (genW_nonneg C) hN.bound hN.one_le hN.present hA.p_pos hA.p_le
    (fun n => (Z.q_mem n).2) hA.bound hT.harm_nonneg hT.strict hNT

end Bridge

theorem unannounced_no_effect {R P A : Type*} (perceive : R → P) (choose : P → A) {r r₀ : R}
    (h : perceive r = perceive r₀) : choose (perceive r) = choose (perceive r₀) := by rw [h]

end Lex.PremiseFactsII
