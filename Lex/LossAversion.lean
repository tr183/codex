import Lex.Supermajority
import Lex.ChooserFacts
import Lex.LambdaRatios

open Finset

namespace Lex.LossAversion

noncomputable def v (κ d : ℝ) : ℝ := min d (κ * d)

variable {κ : ℝ}

theorem v_of_nonneg (hκ : 1 ≤ κ) {d : ℝ} (hd : 0 ≤ d) : v κ d = d :=
  min_eq_left (by nlinarith)

theorem v_of_nonpos (hκ : 1 ≤ κ) {d : ℝ} (hd : d ≤ 0) : v κ d = κ * d :=
  min_eq_right (by nlinarith)

theorem v_zero : v κ 0 = 0 := by simp [v]

theorem v_le (d : ℝ) : v κ d ≤ d := min_le_left _ _

theorem v_le_mul (d : ℝ) : v κ d ≤ κ * d := min_le_right _ _

theorem v_one (d : ℝ) : v 1 d = d := by simp [v]

theorem v_nonneg_iff (hκ : 1 ≤ κ) {d : ℝ} : 0 ≤ v κ d ↔ 0 ≤ d := by
  rcases le_total 0 d with h | h
  · rw [v_of_nonneg hκ h]
  · rw [v_of_nonpos hκ h]; constructor <;> intro h' <;> nlinarith

theorem v_pos_iff (hκ : 1 ≤ κ) {d : ℝ} : 0 < v κ d ↔ 0 < d := by
  rcases le_total 0 d with h | h
  · rw [v_of_nonneg hκ h]
  · rw [v_of_nonpos hκ h]; constructor <;> intro h' <;> nlinarith

theorem v_chooser (hκ : 1 ≤ κ) : Chooser (v κ) := by
  refine ⟨fun x y h => min_le_min h (by nlinarith), ?_⟩
  exact (concaveOn_id convex_univ).inf ((concaveOn_id convex_univ).smul (by linarith : (0 : ℝ) ≤ κ))

theorem refScale_chooser (hκ : 1 ≤ κ) {φ : ℝ → ℝ} (hφ : Chooser φ) (c : ℝ) :
    Chooser fun x => φ (c + v κ (x - c)) := by
  have h1 : Chooser fun y => v κ (1 * y + -c) := Chooser.comp_affine (v_chooser hκ) zero_le_one (-c)
  have h2 : Chooser fun y => φ (y + c) := Chooser.comp_shift hφ c
  have h3 := Chooser.comp h2 h1
  refine ⟨fun x y h => ?_, convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  · have := h3.1 h
    simp only [Function.comp, one_mul, ← sub_eq_add_neg] at this
    simpa [add_comm] using this
  · have := h3.2.2 (Set.mem_univ x) (Set.mem_univ y) hs ht hst
    simp only [Function.comp, one_mul, ← sub_eq_add_neg, smul_eq_mul] at this ⊢
    simpa [add_comm] using this

theorem prefersP_refScale {W : World} {C : Contract W} (hκ : 1 ≤ κ) (c : ℝ) {w w' : C.State → W.Being → ℝ}
    (h : Contract.PrefersP C w w') :
    Contract.PrefersP C (fun s b => c + v κ (w s b - c)) (fun s b => c + v κ (w' s b - c)) := by
  refine h.mono fun T hT φ hφ => ?_
  have := hT (fun x => φ (c + v κ (x - c))) (refScale_chooser hκ hφ c)
  simpa [Contract.valueP] using this

theorem no_position_scale : (∃ U : ℝ → ℝ, ∀ x r, U x - U r = v κ (x - r)) ↔ κ = 1 := by
  constructor
  · rintro ⟨U, hU⟩
    have h1 := hU 1 0
    have h2 := hU 0 1
    simp only [v, sub_zero, zero_sub, mul_one, mul_neg] at h1 h2
    have hs : U 1 - U 0 + (U 0 - U 1) = 0 := by ring
    rw [h1, h2] at hs
    rcases le_total 1 κ with h | h
    · rw [min_eq_left h, min_eq_right (by linarith)] at hs; linarith
    · rw [min_eq_right h, min_eq_left (by linarith)] at hs; linarith
  · rintro rfl
    exact ⟨id, fun x r => by simp [v_one]⟩

theorem round_trip (hκ : 1 ≤ κ) (d : ℝ) : v κ d + v κ (-d) = -((κ - 1) * |d|) := by
  rcases le_total 0 d with h | h
  · rw [v_of_nonneg hκ h, v_of_nonpos hκ (by linarith), abs_of_nonneg h]; ring
  · rw [v_of_nonpos hκ h, v_of_nonneg hκ (by linarith), abs_of_nonpos h]; ring

theorem endowment (hκ : 1 ≤ κ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (h1 : a < κ * c) (h2 : c < κ * a) :
    v κ a + v κ (-c) < 0 ∧ v κ c + v κ (-a) < 0 := by
  rw [v_of_nonneg hκ ha.le, v_of_nonpos hκ (by linarith), v_of_nonneg hκ hc.le, v_of_nonpos hκ (by linarith)]
  constructor <;> linarith

theorem no_endowment_one (a c : ℝ) : 0 ≤ v 1 a + v 1 (-c) ∨ 0 ≤ v 1 c + v 1 (-a) := by
  simp only [v_one]; by_contra h; push Not at h; linarith [h.1, h.2]

section Quota

open Supermajority

variable {σ : Type*} (S : Finset σ) (pr : σ → ℝ) (cnt : σ → ℕ) (n : ℕ)

noncomputable def refWelfare (κ g ℓ e : ℝ) (q : ℕ) : ℝ :=
  ∑ s ∈ S, pr s * (if q ≤ cnt s then (cnt s : ℝ) * v κ g + ((n : ℝ) - cnt s) * v κ (-ℓ) - e else 0)

variable {S pr cnt n}

theorem refWelfare_eq (hκ : 1 ≤ κ) {g ℓ : ℝ} (hg : 0 ≤ g) (hℓ : 0 ≤ ℓ) (e : ℝ) (q : ℕ) :
    refWelfare S pr cnt n κ g ℓ e q = (∑ s ∈ S, pr s * (g * cnt s)) - cost S pr cnt n (κ * ℓ) g e q := by
  unfold refWelfare cost
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [v_of_nonneg hκ hg, v_of_nonpos hκ (by linarith)]
  split_ifs <;> ring

theorem ref_optimal_iff (hκ : 1 ≤ κ) (hpr : ∀ s ∈ S, 0 ≤ pr s) (hcnt : ∀ s ∈ S, cnt s ≤ n) {g ℓ e : ℝ} (hg : 0 ≤ g)
    (hℓ : 0 ≤ ℓ) (hpos : ∀ k ≤ n, 0 < mass S pr cnt k) {q : ℕ} (hq : q ≤ n + 1) :
    (∀ m, refWelfare S pr cnt n κ g ℓ e m ≤ refWelfare S pr cnt n κ g ℓ e q) ↔
      AtThreshold n (κ * ℓ) g e q := by
  rw [← optimal_iff hpr hcnt (by nlinarith) hpos hq]
  unfold Optimal
  simp only [refWelfare_eq hκ hg hℓ]
  exact forall_congr' fun m => sub_le_sub_iff_left _

theorem ref_quota_fraction {n : ℕ} {g ℓ : ℝ} (hκ : 1 ≤ κ) (hg : 0 ≤ g) (hℓ : 0 < ℓ) (hn : 0 < n) {q : ℕ} (hq0 : q ≠ 0)
    (hq1 : q ≠ n + 1) (h : AtThreshold n (κ * ℓ) g 0 q) :
    κ * ℓ / (κ * ℓ + g) ≤ q / n ∧ (q : ℝ) / n ≤ κ * ℓ / (κ * ℓ + g) + 1 / n :=
  quota_fraction (by nlinarith) hn hq0 hq1 h

variable (S pr cnt n) in

noncomputable def refWelfare2 (κ g ℓI ℓH e : ℝ) (q : ℕ) : ℝ :=
  ∑ s ∈ S, pr s * (if q ≤ cnt s then (cnt s : ℝ) * v κ g + ((n : ℝ) - cnt s) * (v κ (-ℓI) + v 1 (-ℓH)) - e else 0)

theorem refWelfare2_eq (hκ : 1 ≤ κ) {g ℓI ℓH : ℝ} (hg : 0 ≤ g) (hI : 0 ≤ ℓI) (e : ℝ) (q : ℕ) :
    refWelfare2 S pr cnt n κ g ℓI ℓH e q =
      (∑ s ∈ S, pr s * (g * cnt s)) - cost S pr cnt n (κ * ℓI + ℓH) g e q := by
  unfold refWelfare2 cost
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [v_of_nonneg hκ hg, v_of_nonpos hκ (by linarith), v_one]
  split_ifs <;> ring

theorem ref2_optimal_iff (hκ : 1 ≤ κ) (hpr : ∀ s ∈ S, 0 ≤ pr s) (hcnt : ∀ s ∈ S, cnt s ≤ n) {g ℓI ℓH e : ℝ}
    (hg : 0 ≤ g) (hI : 0 ≤ ℓI) (hH : 0 ≤ ℓH) (hpos : ∀ k ≤ n, 0 < mass S pr cnt k) {q : ℕ} (hq : q ≤ n + 1) :
    (∀ m, refWelfare2 S pr cnt n κ g ℓI ℓH e m ≤ refWelfare2 S pr cnt n κ g ℓI ℓH e q) ↔
      AtThreshold n (κ * ℓI + ℓH) g e q := by
  rw [← optimal_iff hpr hcnt (by nlinarith) hpos hq]
  unfold Optimal
  simp only [refWelfare2_eq hκ hg hI]
  exact forall_congr' fun m => sub_le_sub_iff_left _

theorem refWelfare2_no_income (hκ : 1 ≤ κ) {g ℓH : ℝ} (hg : 0 ≤ g) (e : ℝ) (q : ℕ) :
    refWelfare2 S pr cnt n κ g 0 ℓH e q = refWelfare2 S pr cnt n 1 g 0 ℓH e q := by
  rw [refWelfare2_eq hκ hg (le_refl 0), refWelfare2_eq (le_refl 1) hg (le_refl 0)]; simp only [mul_zero]

end Quota

noncomputable def kfrac (κ : ℝ) : ℝ := κ / (1 + κ)

theorem kfrac_one : kfrac 1 = 1 / 2 := by norm_num [kfrac]

theorem kfrac_four : kfrac 4 = 4 / 5 := by norm_num [kfrac]

theorem kfrac_lt_one (hκ : 0 ≤ κ) : kfrac κ < 1 := by
  unfold kfrac; rw [div_lt_one (by linarith)]; linarith

theorem kfrac_strictMono : StrictMonoOn kfrac (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  unfold kfrac
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem half_lt_kfrac_iff (hκ : 0 ≤ κ) : 1 / 2 < kfrac κ ↔ 1 < κ := by
  unfold kfrac; rw [lt_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

theorem two_thirds_iff (hκ : 0 ≤ κ) : 2 / 3 ≤ kfrac κ ↔ 2 ≤ κ := by
  unfold kfrac; rw [le_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

theorem three_quarters_iff (hκ : 0 ≤ κ) : 3 / 4 ≤ kfrac κ ↔ 3 ≤ κ := by
  unfold kfrac; rw [le_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

theorem kfrac_three_halves : kfrac (3 / 2) = 3 / 5 := by norm_num [kfrac]

theorem kfrac_two : kfrac 2 = 2 / 3 := by norm_num [kfrac]

theorem kfrac_five_halves : kfrac (5 / 2) = 5 / 7 := by norm_num [kfrac]

theorem kfrac_band (h1 : 1 ≤ κ) (h2 : κ ≤ 5 / 2) : 1 / 2 ≤ kfrac κ ∧ kfrac κ ≤ 5 / 7 := by
  rw [← kfrac_one, ← kfrac_five_halves]
  exact ⟨kfrac_strictMono.monotoneOn (by simp) (by simp; linarith) h1,
    kfrac_strictMono.monotoneOn (by simp; linarith) (by norm_num) h2⟩

theorem kfrac_central (h1 : 3 / 2 ≤ κ) (h2 : κ ≤ 2) : 3 / 5 ≤ kfrac κ ∧ kfrac κ ≤ 2 / 3 := by
  rw [← kfrac_three_halves, ← kfrac_two]
  exact ⟨kfrac_strictMono.monotoneOn (by simp; norm_num) (by simp; linarith) h1,
    kfrac_strictMono.monotoneOn (by simp; linarith) (by norm_num) h2⟩

theorem mixed_frac {g t : ℝ} (hg : 0 < g) (hκ : 1 ≤ κ) (ht : 0 ≤ t) :
    (κ * (t * g) + (1 - t) * g) / (κ * (t * g) + (1 - t) * g + g) = (1 + (κ - 1) * t) / (2 + (κ - 1) * t) := by
  rw [div_eq_div_iff (by nlinarith [mul_nonneg (sub_nonneg.2 hκ) ht]) (by nlinarith [mul_nonneg (sub_nonneg.2 hκ) ht])]
  ring

theorem kfrac_inv (hκ : 0 ≤ κ) {f : ℝ} (hf : f < 1) : kfrac κ = f ↔ κ = f / (1 - f) := by
  unfold kfrac
  rw [div_eq_iff (by linarith), eq_div_iff (by linarith)]
  constructor <;> intro h <;> linarith

theorem frac_equal_stakes (hκ : 0 ≤ κ) {g : ℝ} (hg : 0 < g) : κ * g / (κ * g + g) = kfrac κ := by
  unfold kfrac
  rw [div_eq_div_iff (by nlinarith) (by linarith)]; ring

theorem rho_frac {g ρ : ℝ} (hg : 0 < g) (hκρ : 0 ≤ κ * ρ) : κ * (ρ * g) / (κ * (ρ * g) + g) = κ * ρ / (κ * ρ + 1) := by
  rw [div_eq_div_iff (by nlinarith) (by linarith)]; ring

theorem rho_two_at_two : (2 : ℝ) * 2 / (2 * 2 + 1) = 4 / 5 := by norm_num

theorem atThreshold_kappa_iff {n q : ℕ} (hq0 : 0 < q) (hqn : q ≤ n) :
    Supermajority.AtThreshold n κ 1 0 q ↔ ((q : ℝ) - 1 ≤ κ * ((n : ℝ) - q + 1) ∧ κ * ((n : ℝ) - q) ≤ q) := by
  unfold Supermajority.AtThreshold
  have h0 : q ≠ 0 := by omega
  have h1 : q ≠ n + 1 := by omega
  simp only [h0, h1, false_or, add_zero]
  constructor
  · rintro ⟨a, b⟩; constructor <;> nlinarith
  · rintro ⟨a, b⟩; constructor <;> nlinarith

theorem majority_iff {m : ℕ} (hm : 0 < m) :
    Supermajority.AtThreshold (2 * m + 1) κ 1 0 (m + 1) ↔ ((m : ℝ) ≤ κ * (m + 1) ∧ κ * m ≤ m + 1) := by
  rw [atThreshold_kappa_iff (by omega) (by omega)]
  push_cast
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith

theorem majority_fails {m : ℕ} (hm : 0 < m) (h : 1 < (m : ℝ) * (κ - 1)) :
    ¬ Supermajority.AtThreshold (2 * m + 1) κ 1 0 (m + 1) := by
  rw [majority_iff hm]; rintro ⟨-, b⟩; nlinarith

theorem majority_three_halves_iff {m : ℕ} (hm : 0 < m) :
    Supermajority.AtThreshold (2 * m + 1) (3 / 2) 1 0 (m + 1) ↔ m ≤ 2 := by
  rw [majority_iff hm]
  constructor
  · rintro ⟨-, b⟩; have : (m : ℝ) ≤ 2 := by linarith
    exact_mod_cast this
  · intro h; have : (m : ℝ) ≤ 2 := by exact_mod_cast h
    constructor <;> nlinarith

theorem majority_five_halves_fails {m : ℕ} (hm : 0 < m) :
    ¬ Supermajority.AtThreshold (2 * m + 1) (5 / 2) 1 0 (m + 1) := by
  rw [majority_iff hm]; rintro ⟨-, b⟩
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem majority_at_one {m : ℕ} (hm : 0 < m) : Supermajority.AtThreshold (2 * m + 1) 1 1 0 (m + 1) := by
  rw [majority_iff hm]; constructor <;> linarith

namespace Plane

open LambdaRatios.Plane

noncomputable def felt (κ : ℝ) (x : ℝ × ℝ) : ℝ := v κ x.1 + v κ x.2

variable {lam a c : ℝ}

theorem pareto_ref_iff (hκ : 1 ≤ κ) (hlam : 1 ≤ lam) (hc : 0 < c) :
    (∃ x ∈ Reached lam a c, ParetoAbove (v κ x.1, v κ x.2) 0) ↔ lam * c < a := by
  rw [← pareto_iff hlam hc]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  simp only [ParetoAbove, Prod.fst_zero, Prod.snd_zero, v_nonneg_iff hκ, v_pos_iff hκ]

theorem felt_full (hκ : 1 ≤ κ) (h : lam * c ≤ a) : felt κ ((a, -c) + (0 - lam * c, c - lam * 0)) = a - lam * c := by
  simp only [felt, Prod.fst_add, Prod.snd_add]
  rw [v_of_nonneg hκ (by linarith), v_of_nonneg hκ (by linarith)]; ring

theorem felt_none (hκ : 1 ≤ κ) (ha : 0 ≤ a) (hc : 0 ≤ c) : felt κ (a, -c) = a - κ * c := by
  simp only [felt]; rw [v_of_nonneg hκ ha, v_of_nonpos hκ (by linarith)]; ring

theorem comp_better_iff (hc : 0 < c) : a - κ * c < a - lam * c ↔ lam < κ := by
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

theorem util_ref_iff (hκ : 1 ≤ κ) (hlam : 1 ≤ lam) (hc : 0 < c) :
    (∃ x ∈ Reached lam a c, 0 < felt κ x) ↔ min lam κ * c < a := by
  constructor
  · rintro ⟨x, ⟨d, ⟨r, s, hr, hs, rfl⟩, rfl | rfl⟩, hx⟩
    · exfalso
      simp only [felt] at hx
      have k1 := v_le (κ := κ) (s - lam * r)
      have k2 := v_le (κ := κ) (r - lam * s)
      nlinarith [mul_nonneg (sub_nonneg.2 hlam) hr, mul_nonneg (sub_nonneg.2 hlam) hs]
    · simp only [felt, Prod.fst_add, Prod.snd_add] at hx
      have k1 : v κ (a + (s - lam * r)) ≤ a + (s - lam * r) := v_le _
      rcases le_total 0 (-c + (r - lam * s)) with h2 | h2
      · rw [v_of_nonneg hκ h2] at hx
        have hls : 0 ≤ lam * s := by nlinarith
        have hrc : 0 ≤ r - c := by linarith
        have : lam * c < a := by
          nlinarith [mul_nonneg (sub_nonneg.2 hlam) hs, mul_nonneg (sub_nonneg.2 hlam) hrc]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) hc.le) this
      · rw [v_of_nonpos hκ h2] at hx
        rcases le_total κ lam with hk | hk
        · have : κ * c < a := by
            nlinarith [mul_nonneg (sub_nonneg.2 hk) hr, mul_nonneg (by nlinarith : (0:ℝ) ≤ κ * lam - 1) hs]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hc.le) this
        · have : lam * c < a := by
            nlinarith [mul_nonneg (sub_nonneg.2 hk) (by linarith : (0:ℝ) ≤ c + lam * s - r),
              mul_nonneg (by nlinarith : (0:ℝ) ≤ lam * lam - 1) hs,
              mul_nonneg (sub_nonneg.2 hk) hs, mul_nonneg (sub_nonneg.2 hlam) hs]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) hc.le) this
  · intro h
    rcases le_total lam κ with hk | hk
    · rw [min_eq_left hk] at h
      refine ⟨_, ⟨_, ⟨c, 0, hc.le, le_refl _, rfl⟩, Or.inr rfl⟩, ?_⟩
      rw [felt_full hκ h.le]; linarith
    · rw [min_eq_right hk] at h
      refine ⟨_, ⟨_, ⟨0, 0, le_refl _, le_refl _, rfl⟩, Or.inr rfl⟩, ?_⟩
      have : ((a, -c) + (0 - lam * 0, 0 - lam * 0) : ℝ × ℝ) = (a, -c) := by ext <;> simp
      rw [this, felt_none hκ (by nlinarith) hc.le]; linarith

theorem split_empty (hκ : 1 ≤ κ) (hlam : 1 ≤ lam) (hc : 0 < c) (hk : lam ≤ κ) (hal : a ≤ lam * c) :
    ¬ ∃ x ∈ Reached lam a c, 0 < felt κ x := by
  rw [util_ref_iff hκ hlam hc, min_eq_left hk]; linarith

theorem split_remains (hκ : 1 ≤ κ) (hlam : 1 ≤ lam) (hc : 0 < c) (hka : κ * c < a) (hal : a ≤ lam * c) :
    0 < felt κ (a, -c) ∧ ¬ ∃ x ∈ Reached lam a c, ParetoAbove (v κ x.1, v κ x.2) 0 := by
  refine ⟨by rw [felt_none hκ (by nlinarith) hc.le]; linarith, fun h => ?_⟩
  have := (pareto_ref_iff hκ hlam hc).1 h; linarith

theorem third_party (hκ : 1 ≤ κ) (hlam : 1 ≤ lam) (ha : 0 ≤ a) {r : ℝ} (hr : 0 ≤ r) (hrc : r ≤ c) :
    v κ a + v κ (-(lam * r)) + v κ (r - c) = a - κ * lam * r - κ * (c - r) ∧
      a - κ * lam * r - κ * (c - r) ≤ a - κ * c := by
  rw [v_of_nonneg hκ ha, v_of_nonpos hκ (by nlinarith), v_of_nonpos hκ (by linarith)]
  constructor
  · ring
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ κ) (mul_nonneg (sub_nonneg.2 hlam) hr)]

end Plane

end Lex.LossAversion
