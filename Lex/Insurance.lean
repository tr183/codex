import Lex.Finance
import Lex.MarketFailures
import Lex.Torts
import Lex.EqualRights
import Lex.Worlds
import Lex.GeneralTheorems
import Lex.SharesGain

open Finset Filter Topology

namespace Lex.Insurance

open Contract (mass gsum expect prefers_of_gsum superior_of_gsum not_justified_of_superior superior_of_expect'
  prefers_of_expect expect_le_of_floor not_justified_of_better not_superior_of_floor not_superior_of_lt two_contract
  total Transfers superior_of_paretoBetter not_superior_of_util gsum_eq gsum_le_of_sure Pool Fair mandate_stands
  exAnteFreedomStrict_of_floor selfMandate_fails selfMandate_breaks_rule)

section Market

noncomputable def eu (u : ℝ → ℝ) (w d p c P : ℝ) : ℝ := (1 - p) * u (w - P) + p * u (w - d + c - P)

theorem eu_full (u : ℝ → ℝ) (w d p P : ℝ) : eu u w d p d P = u (w - P) := by
  unfold eu
  rw [show w - d + d - P = w - P by ring]
  ring

theorem eu_fair_le {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) {w d p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    eu u w d p c (p * c) ≤ u (w - p * d) := by
  have key := hu.2 (Set.mem_univ (w - p * c)) (Set.mem_univ (w - d + c - p * c)) (sub_nonneg.2 hp1) hp0
    (by ring)
  simp only [smul_eq_mul] at key
  rw [show (1 - p) * (w - p * c) + p * (w - d + c - p * c) = w - p * d by ring] at key
  exact key

theorem eu_fair_lt {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ Set.univ u) {w d p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc : c ≠ d) : eu u w d p c (p * c) < u (w - p * d) := by
  have hne : w - p * c ≠ w - d + c - p * c := fun e => hc (by linarith)
  have key := hu.2 (Set.mem_univ (w - p * c)) (Set.mem_univ (w - d + c - p * c)) hne (sub_pos.2 hp1) hp0
    (by ring)
  simp only [smul_eq_mul] at key
  rw [show (1 - p) * (w - p * c) + p * (w - d + c - p * c) = w - p * d by ring] at key
  exact key

theorem separation_underinsures {u : ℝ → ℝ} (hu : StrictMono u) {w d pL pH cL : ℝ} (hd : 0 < d) (hpLH : pL < pH)
    (hcL : cL ≤ d) (hIC : eu u w d pH cL (pL * cL) ≤ u (w - pH * d)) : cL < d := by
  rcases hcL.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [h, eu_full] at hIC
    have h1 : u (w - pH * d) < u (w - pL * d) := hu (by nlinarith)
    linarith

theorem low_risks_lose {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ Set.univ u) {w d pL cL : ℝ} (hp0 : 0 < pL)
    (hp1 : pL < 1) (hcL : cL < d) : eu u w d pL cL (pL * cL) < u (w - pL * d) :=
  eu_fair_lt hu hp0 hp1 hcL.ne

theorem rs_separation {u : ℝ → ℝ} (hmono : StrictMono u) (hu : StrictConcaveOn ℝ Set.univ u) {w d pL pH cL : ℝ}
    (hd : 0 < d) (hp0 : 0 < pL) (hpLH : pL < pH) (hpH : pH ≤ 1) (hcL : cL ≤ d)
    (hIC : eu u w d pH cL (pL * cL) ≤ u (w - pH * d)) :
    cL < d ∧ eu u w d pL cL (pL * cL) < u (w - pL * d) := by
  have h1 := separation_underinsures hmono hd hpLH hcL hIC
  exact ⟨h1, low_risks_lose hu hp0 (by linarith) h1⟩

theorem cream_skim {u : ℝ → ℝ} {w d pL pH c0 P0 A B : ℝ} (hpL : 0 ≤ pL) (hpLH : pL < pH) (hpH : pH ≤ 1)
    (hA : HasDerivAt u A (w - P0)) (hB : HasDerivAt u B (w - d + c0 - P0)) (hA0 : 0 < A) (hB0 : 0 < B)
    (hc0 : 0 < c0) (hprof : pL * c0 < P0) :
    ∃ c P, 0 ≤ c ∧ c < c0 ∧ eu u w d pL c0 P0 < eu u w d pL c P ∧ eu u w d pH c P < eu u w d pH c0 P0 ∧
      pL * c < P := by
  have hpL1 : 0 < 1 - pL := by linarith
  have hpH0 : 0 < pH := by linarith
  set SL := (1 - pL) * A + pL * B with hSL
  set SH := (1 - pH) * A + pH * B with hSH
  have hSL0 : 0 < SL := by
    have h1 := mul_pos hpL1 hA0
    have h2 := mul_nonneg hpL hB0.le
    rw [hSL]
    linarith
  have hSH0 : 0 < SH := by
    have h1 := mul_nonneg (sub_nonneg.2 hpH) hA0.le
    have h2 := mul_pos hpH0 hB0
    rw [hSH]
    linarith
  have hm : pL * B / SL < pH * B / SH := by
    rw [div_lt_div_iff₀ hSL0 hSH0]
    have e : pL * B * SH - pH * B * SL = - (A * B * (pH - pL)) := by rw [hSL, hSH]; ring
    have h3 := mul_pos (mul_pos hA0 hB0) (sub_pos.2 hpLH)
    linarith
  set k := (pL * B / SL + pH * B / SH) / 2 with hk
  have hkL : pL * B < k * SL := by
    have h1 : pL * B / SL < k := by rw [hk]; linarith
    exact (div_lt_iff₀ hSL0).1 h1
  have hkH : k * SH < pH * B := by
    have h1 : k < pH * B / SH := by rw [hk]; linarith
    exact (lt_div_iff₀ hSH0).1 h1

  have key : ∀ p ε, eu u w d p (c0 - ε) (P0 - k * ε) =
      (fun ε => (1 - p) * u ((w - P0) + ε * k) + p * u ((w - d + c0 - P0) + ε * (k - 1))) ε := by
    intro p ε
    show eu u w d p (c0 - ε) (P0 - k * ε) =
      (1 - p) * u ((w - P0) + ε * k) + p * u ((w - d + c0 - P0) + ε * (k - 1))
    unfold eu
    rw [show w - (P0 - k * ε) = (w - P0) + ε * k by ring,
      show w - d + (c0 - ε) - (P0 - k * ε) = (w - d + c0 - P0) + ε * (k - 1) by ring]
  have key0 : ∀ p, eu u w d p c0 P0 =
      (fun ε => (1 - p) * u ((w - P0) + ε * k) + p * u ((w - d + c0 - P0) + ε * (k - 1))) 0 := by
    intro p
    show eu u w d p c0 P0 = (1 - p) * u ((w - P0) + 0 * k) + p * u ((w - d + c0 - P0) + 0 * (k - 1))
    simp only [zero_mul, add_zero, eu]
  have hderiv : ∀ p, HasDerivAt
      (fun ε => (1 - p) * u ((w - P0) + ε * k) + p * u ((w - d + c0 - P0) + ε * (k - 1)))
      ((1 - p) * (A * k) + p * (B * (k - 1))) 0 := fun p =>
    ((hasDerivAt_line k hA).const_mul (1 - p)).add ((hasDerivAt_line (k - 1) hB).const_mul p)
  have hDL : 0 < (1 - pL) * (A * k) + pL * (B * (k - 1)) := by
    have e : (1 - pL) * (A * k) + pL * (B * (k - 1)) = k * SL - pL * B := by rw [hSL]; ring
    rw [e]
    linarith
  have hDH : (1 - pH) * (A * k) + pH * (B * (k - 1)) < 0 := by
    have e : (1 - pH) * (A * k) + pH * (B * (k - 1)) = k * SH - pH * B := by rw [hSH]; ring
    rw [e]
    linarith
  have hevL := eventually_lt_of_hasDerivAt_pos (hderiv pL) hDL
  have hevH := eventually_gt_of_hasDerivAt_neg (hderiv pH) hDH
  have hevc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c0 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hc0)
  have ht : Tendsto (fun ε : ℝ => (k - pL) * ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := k - pL)).mul
      ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
    rw [mul_zero] at h1
    exact h1
  have hevp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (k - pL) * ε < P0 - pL * c0 :=
    ht.eventually (gt_mem_nhds (by linarith))
  have hevpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hL, hH, hc, hp, hpos⟩ := (hevL.and (hevH.and (hevc.and (hevp.and hevpos)))).exists
  refine ⟨c0 - ε, P0 - k * ε, by linarith, by linarith, ?_, ?_, by nlinarith⟩
  · rw [key0 pL, key pL ε]
    exact hL
  · rw [key0 pH, key pH ε]
    exact hH

theorem no_pooling {u : ℝ → ℝ} {w d pL pH lam c0 A B : ℝ} (hpL : 0 ≤ pL) (hpLH : pL < pH) (hpH : pH ≤ 1)
    (hlam : 0 < lam) (hA : HasDerivAt u A (w - (lam * pH + (1 - lam) * pL) * c0))
    (hB : HasDerivAt u B (w - d + c0 - (lam * pH + (1 - lam) * pL) * c0)) (hA0 : 0 < A) (hB0 : 0 < B)
    (hc0 : 0 < c0) :
    ∃ c P, 0 ≤ c ∧ c < c0 ∧ eu u w d pL c0 ((lam * pH + (1 - lam) * pL) * c0) < eu u w d pL c P ∧
      eu u w d pH c P < eu u w d pH c0 ((lam * pH + (1 - lam) * pL) * c0) ∧ pL * c < P :=
  cream_skim hpL hpLH hpH hA hB hA0 hB0 hc0 (by nlinarith [mul_pos (mul_pos hlam (sub_pos.2 hpLH)) hc0])

noncomputable def uk (x : ℝ) : ℝ := x + min x 7

theorem uk_strictMono : StrictMono uk := fun x y h => by
  unfold uk
  have := min_le_min_right 7 h.le
  linarith

theorem uk_concave : ConcaveOn ℝ Set.univ uk := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, uk]
  have h1 : a * min x 7 + b * min y 7 ≤ a * x + b * y := by
    have := mul_le_mul_of_nonneg_left (min_le_left x 7) ha
    have := mul_le_mul_of_nonneg_left (min_le_left y 7) hb
    linarith
  have h2 : a * min x 7 + b * min y 7 ≤ 7 := by
    have := mul_le_mul_of_nonneg_left (min_le_right x 7) ha
    have := mul_le_mul_of_nonneg_left (min_le_right y 7) hb
    have e : a * 7 + b * 7 = 7 := by rw [← add_mul, hab, one_mul]
    linarith
  have h3 := le_min h1 h2
  have e : a * (x + min x 7) + b * (y + min y 7) = (a * x + b * y) + (a * min x 7 + b * min y 7) := by ring
  rw [e]
  linarith

theorem uk_hi {x : ℝ} (hx : 7 ≤ x) : uk x = x + 7 := by
  unfold uk
  rw [min_eq_right hx]

theorem uk_lo {x : ℝ} (hx : x ≤ 7) : uk x = 2 * x := by
  unfold uk
  rw [min_eq_left hx]
  ring

theorem rs_high_lo {c : ℝ} (h4 : c ≤ 4) : eu uk 10 6 (1 / 2) c (1 / 4 * c) = 25 / 2 + 5 / 8 * c := by
  have h1 : uk (10 - 1 / 4 * c) = 10 - 1 / 4 * c + 7 := uk_hi (by linarith)
  have h2 : uk (10 - 6 + c - 1 / 4 * c) = 2 * (10 - 6 + c - 1 / 4 * c) := uk_lo (by linarith)
  unfold eu
  rw [h1, h2]
  ring

theorem rs_high_hi {c : ℝ} (h4 : 4 ≤ c) (h6 : c ≤ 6) : eu uk 10 6 (1 / 2) c (1 / 4 * c) = 14 + 1 / 4 * c := by
  have h1 : uk (10 - 1 / 4 * c) = 10 - 1 / 4 * c + 7 := uk_hi (by linarith)
  have h2 : uk (10 - 6 + c - 1 / 4 * c) = 10 - 6 + c - 1 / 4 * c + 7 := uk_hi (by linarith)
  unfold eu
  rw [h1, h2]
  ring

theorem rs_low_lo {c : ℝ} (h4 : c ≤ 4) : eu uk 10 6 (1 / 4) c (1 / 4 * c) = 59 / 4 + 3 / 16 * c := by
  have h1 : uk (10 - 1 / 4 * c) = 10 - 1 / 4 * c + 7 := uk_hi (by linarith)
  have h2 : uk (10 - 6 + c - 1 / 4 * c) = 2 * (10 - 6 + c - 1 / 4 * c) := uk_lo (by linarith)
  unfold eu
  rw [h1, h2]
  ring

theorem rs_example_menu :
    (∀ c, 0 ≤ c → c ≤ 6 → (eu uk 10 6 (1 / 2) c (1 / 4 * c) ≤ eu uk 10 6 (1 / 2) 6 (1 / 2 * 6) ↔ c ≤ 12 / 5)) ∧
    (∀ c, 0 ≤ c → c ≤ 12 / 5 → eu uk 10 6 (1 / 4) c (1 / 4 * c) ≤ eu uk 10 6 (1 / 4) (12 / 5) (1 / 4 * (12 / 5))) ∧
    eu uk 10 6 (1 / 4) (12 / 5) (1 / 4 * (12 / 5)) = 76 / 5 ∧ eu uk 10 6 (1 / 2) 6 (1 / 2 * 6) = 14 ∧
    (12 / 5 : ℝ) < 6 := by
  have h14 : eu uk 10 6 (1 / 2) 6 (1 / 2 * 6) = 14 := by
    have e : uk (10 - 1 / 2 * 6) = 10 - 1 / 2 * 6 + 7 := uk_hi (by norm_num)
    rw [eu_full, e]
    norm_num
  have h76 : eu uk 10 6 (1 / 4) (12 / 5) (1 / 4 * (12 / 5)) = 76 / 5 := by
    rw [rs_low_lo (c := 12 / 5) (by norm_num)]
    norm_num
  refine ⟨fun c _ h6 => ?_, fun c _ h12 => ?_, h76, h14, by norm_num⟩
  · rw [h14]
    rcases le_total c 4 with h4 | h4
    · rw [rs_high_lo h4]
      constructor <;> intro h <;> linarith
    · rw [rs_high_hi h4 h6]
      constructor <;> intro h <;> linarith
  · rw [h76, rs_low_lo (c := c) (by linarith)]
    linarith

theorem rs_example_upset :
    eu uk 10 6 (1 / 4) (12 / 5) (1 / 4 * (12 / 5)) < eu uk 10 6 (1 / 4) 6 (17 / 10) ∧
    eu uk 10 6 (1 / 2) 6 (1 / 2 * 6) < eu uk 10 6 (1 / 2) 6 (17 / 10) ∧
    0 < 17 / 10 - (1 / 10 * (1 / 2) + 9 / 10 * (1 / 4)) * (6 : ℝ) := by
  have e : uk (10 - 17 / 10) = 10 - 17 / 10 + 7 := uk_hi (by norm_num)
  have hp : eu uk 10 6 (1 / 4) 6 (17 / 10) = 153 / 10 := by
    rw [eu_full, e]
    norm_num
  have hp' : eu uk 10 6 (1 / 2) 6 (17 / 10) = 153 / 10 := by
    rw [eu_full, e]
    norm_num
  rw [hp, hp', (rs_example_menu).2.2.1, (rs_example_menu).2.2.2.1]
  norm_num

theorem wm_example :
    eu uk 10 6 (1 / 4) (12 / 5) (1 / 4 * (12 / 5)) <
      eu uk 10 6 (1 / 4) 6 ((1 / 10 * (1 / 2) + 9 / 10 * (1 / 4)) * 6) ∧
    eu uk 10 6 (1 / 2) 6 (1 / 2 * 6) < eu uk 10 6 (1 / 2) 6 ((1 / 10 * (1 / 2) + 9 / 10 * (1 / 4)) * 6) := by
  have e : uk (10 - (1 / 10 * (1 / 2) + 9 / 10 * (1 / 4)) * 6) =
      10 - (1 / 10 * (1 / 2) + 9 / 10 * (1 / 4)) * 6 + 7 := uk_hi (by norm_num)
  have hp : ∀ p : ℝ, eu uk 10 6 p 6 ((1 / 10 * (1 / 2) + 9 / 10 * (1 / 4)) * 6) = 307 / 20 := fun p => by
    rw [eu_full, e]
    norm_num
  rw [hp, hp, (rs_example_menu).2.2.1, (rs_example_menu).2.2.2.1]
  norm_num

theorem opt_out_example :
    eu uk 10 6 (1 / 4) 6 ((3 / 4 * (1 / 2) + 1 / 4 * (1 / 4)) * 6) < eu uk 10 6 (1 / 4) 0 0 ∧
    (3 / 4 * (1 / 2) + 1 / 4 * (1 / 4)) * 6 < (1 / 2 * 6 : ℝ) := by
  have h1 : eu uk 10 6 (1 / 4) 6 ((3 / 4 * (1 / 2) + 1 / 4 * (1 / 4)) * 6) = 115 / 8 := by
    have e : uk (10 - (3 / 4 * (1 / 2) + 1 / 4 * (1 / 4)) * 6) =
        10 - (3 / 4 * (1 / 2) + 1 / 4 * (1 / 4)) * 6 + 7 := uk_hi (by norm_num)
    rw [eu_full, e]
    norm_num
  have h2 : eu uk 10 6 (1 / 4) 0 0 = 59 / 4 := by
    have e1 : uk (10 - 0) = 10 - 0 + 7 := uk_hi (by norm_num)
    have e2 : uk (10 - 6 + 0 - 0) = 2 * (10 - 6 + 0 - 0) := uk_lo (by norm_num)
    unfold eu
    rw [e1, e2]
    norm_num
  rw [h1, h2]
  norm_num

theorem adverse_selection {lam pL pH d rL : ℝ} (hfail : rL < lam * (pL * d) + (1 - lam) * (pH * d)) :
    ∀ P : ℝ, -P = MarketFailures.lemonValue lam (-rL) (-(pL * d)) (-(pH * d)) (-P) → rL < P := by
  intro P hP
  have h := MarketFailures.lemons_unravel (lam := lam) (sG := -rL) (bG := -(pL * d)) (bB := -(pH * d))
    (by nlinarith) (-P) hP
  linarith

theorem unravels {pL pH lam d : ℝ} (hpLH : pL < pH) (hlam : lam < 1) (hd : 0 < d) :
    (lam * pH + (1 - lam) * pL) * d < pH * d := by
  nlinarith [mul_pos (mul_pos (sub_pos.2 hlam) (sub_pos.2 hpLH)) hd]

theorem hirshleifer {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {w d pL pH lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    lam * φ (w - pH * d) + (1 - lam) * φ (w - pL * d) ≤ φ (w - (lam * pH + (1 - lam) * pL) * d) := by
  have key := hφ.2 (Set.mem_univ (w - pH * d)) (Set.mem_univ (w - pL * d)) h0 (sub_nonneg.2 h1) (by ring)
  simp only [smul_eq_mul] at key
  rw [show lam * (w - pH * d) + (1 - lam) * (w - pL * d) = w - (lam * pH + (1 - lam) * pL) * d by ring] at key
  exact key

theorem hirshleifer_strict {φ : ℝ → ℝ} (hφ : StrictConcaveOn ℝ Set.univ φ) {w d pL pH lam : ℝ} (h0 : 0 < lam)
    (h1 : lam < 1) (hp : pL ≠ pH) (hd : d ≠ 0) :
    lam * φ (w - pH * d) + (1 - lam) * φ (w - pL * d) < φ (w - (lam * pH + (1 - lam) * pL) * d) := by
  have hne : w - pH * d ≠ w - pL * d := by
    intro e
    have h2 : (pH - pL) * d = 0 := by rw [sub_mul]; linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hp (by linarith)
    · exact hd h3
  have key := hφ.2 (Set.mem_univ (w - pH * d)) (Set.mem_univ (w - pL * d)) hne h0 (sub_pos.2 h1) (by ring)
  simp only [smul_eq_mul] at key
  rw [show lam * (w - pH * d) + (1 - lam) * (w - pL * d) = w - (lam * pH + (1 - lam) * pL) * d by ring] at key
  exact key

def net (w P D p c : ℝ) : ℝ := w - P - p * D - c

theorem pauly {w P p1 p0 c : ℝ} (hc : 0 < c) : net w P 0 p1 c < net w P 0 p0 0 := by
  unfold net
  linarith

theorem deductible_deters_iff {w P D p1 p0 c : ℝ} : net w P D p0 0 < net w P D p1 c ↔ c < (p0 - p1) * D := by
  unfold net
  rw [sub_mul]
  constructor <;> intro h <;> linarith

theorem ratedPremium_efficient {X : Type*} {c π : X → ℝ} {d : ℝ} {x : X} :
    Lex.Minimizes (fun y => c y + π y * d) x ↔ Torts.EfficientCare c π d x :=
  Torts.rated_premium_iff

theorem flatPremium_minimizes {X : Type*} {c : X → ℝ} {P : ℝ} {x : X} :
    Lex.Minimizes (fun y => c y + P) x ↔ Lex.Minimizes c x :=
  Torts.flat_premium_iff

theorem least_deductible {φ : ℝ → ℝ} (hφ : Chooser φ) {w d p c D D' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hD : 0 ≤ D) (hDD : D ≤ D') :
    p * φ (w - p * (d - D') - c - D') + (1 - p) * φ (w - p * (d - D') - c) ≤
      p * φ (w - p * (d - D) - c - D) + (1 - p) * φ (w - p * (d - D) - c) := by
  have hq : 0 ≤ 1 - p := sub_nonneg.2 hp1
  refine two_contract hφ hp0 hq ?_ ?_ ?_ ?_ (le_of_eq (by ring))
  · nlinarith [mul_nonneg hq (sub_nonneg.2 hDD)]
  · nlinarith [mul_nonneg hq hD, mul_nonneg hp0 (hD.trans hDD)]
  · nlinarith [mul_nonneg hq (hD.trans hDD), mul_nonneg hp0 hD]
  · nlinarith [mul_nonneg hp0 (sub_nonneg.2 hDD)]

theorem concealment_mean_eq {w d pL pH : ℝ} (hpH : pH ≠ 0) :
    (1 - pH) * (w - pL * d) + pH * (w - pL * d - d + pL / pH * d) = w - pH * d := by
  have e : pH * (pL / pH * d) = pL * d := by
    rw [show pH * (pL / pH * d) = pL / pH * pH * d by ring, div_mul_cancel₀ _ hpH]
  linear_combination e

theorem proportional_no_gain {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {w d pL pH : ℝ} (hpH0 : 0 < pH)
    (hpH1 : pH ≤ 1) :
    (1 - pH) * φ (w - pL * d) + pH * φ (w - pL * d - d + pL / pH * d) ≤ φ (w - pH * d) := by
  have key := hφ.2 (Set.mem_univ (w - pL * d)) (Set.mem_univ (w - pL * d - d + pL / pH * d))
    (sub_nonneg.2 hpH1) hpH0.le (by ring)
  simp only [smul_eq_mul] at key
  rw [concealment_mean_eq hpH0.ne'] at key
  exact key

theorem avoidance_mean_lt {w d pL pH : ℝ} (hpos : 0 < pL * d) :
    (1 - pH) * (w - pL * d) + pH * (w - pL * d - d) < w - pH * d := by
  nlinarith

theorem insurer_gain_eq (θ Rh Rs k : ℝ) :
    Finance.riskGain θ Rh Rs k = Finance.putValue θ k - (Rs - θ * Rh) :=
  Finance.riskGain_eq θ Rh Rs k

theorem flatLevy_hazard {θ Rh Rs k : ℝ} (hθ : θ < 1) (hk : k < Finance.kStar θ Rh Rs) :
    0 < Finance.riskGain θ Rh Rs k :=
  (Finance.riskGain_pos_iff hθ).2 hk

theorem ratedLevy_deters {θ Rh Rs k : ℝ} (hΔ : θ * Rh < Rs) :
    Finance.riskGain θ Rh Rs k - Finance.putValue θ k < 0 := by
  rw [Finance.riskGain_eq]
  linarith

end Market

section Veil

variable {W : World} {C : Contract W}

theorem testPricing_not_justified [Nonempty C.State] {G : Finset W.Being} {lT lC : C.Law} {a q : ℝ}
    {π : W.Being → ℝ} (hT : ∀ s, ∀ b ∈ G, C.welfare lT s b = a - π b)
    (hC : ∀ s, ∀ b ∈ G, C.welfare lC s b = a - q) (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * π b)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b = C.welfare lC s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < π b₀) (hf : lC ∈ C.feasible) : C.Superior lC lT ∧ ¬ C.Justified lT := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.State)
  have hP := Pool.of_rated hT hC hbud hout
  have hlow : C.welfare lT s₀ b₀ < a - q := by rw [hT s₀ b₀ hb₀]; linarith
  exact ⟨hP.superior hb₀ hlow, hP.not_justified hb₀ hlow hf⟩

theorem noDutyToTest_superior [Nonempty C.State] {G : Finset W.Being} {lT lN : C.Law} {a q : ℝ}
    {π : W.Being → ℝ} (hT : ∀ s, ∀ b ∈ G, C.welfare lT s b = a - π b)
    (hN : ∀ s, ∀ b ∈ G, C.welfare lN s b = a - q) (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * π b)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b = C.welfare lN s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < π b₀) : C.Superior lN lT := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.State)
  exact (Pool.of_rated hT hN hbud hout).superior hb₀ (s₀ := s₀) (by rw [hT s₀ b₀ hb₀]; linarith)

theorem mandate_superior {G : Finset W.Being} {lA lM : C.Law} {v : ℝ} (hP : Pool C G lA lM v) {s₀ : C.State}
    {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hlow : C.welfare lA s₀ b₀ < v) (hf : lM ∈ C.feasible) :
    C.Superior lM lA ∧ ¬ C.Justified lA :=
  ⟨hP.superior hb₀ hlow, hP.not_justified hb₀ hlow hf⟩

theorem optOut {l : C.Law} {s : C.State} {b : W.Being} {buy decline : C.Action} {p g : ℝ}
    (h : Contract.Choice C l s b buy decline p g) (hb : W.actor b) (hs : C.selfish s b) (hg : g < 0) :
    C.act l s b ≠ buy :=
  h.declines hb hs hg

theorem flat_no_care {l : C.Law} {s : C.State} {b : W.Being} {care noCare : C.Action} {p c : ℝ}
    (h : Contract.Choice C l s b care noCare p (-c)) (hb : W.actor b) (hs : C.selfish s b) (hc : 0 < c) :
    C.act l s b ≠ care :=
  h.declines hb hs (by linarith)

theorem rated_care {l : C.Law} {s : C.State} {b : W.Being} {care noCare : C.Action} {p g c : ℝ}
    (h : Contract.Choice C l s b care noCare p (g - c)) (hb : W.actor b) (hs : C.selfish s b) (hgc : c < g) :
    C.act l s b ≠ noCare :=
  h.takes hb hs (by linarith)

theorem flat_not_justified {G : Finset W.Being} {lF lR : C.Law} {xF xR : ℝ}
    (hF : ∀ s, ∀ b ∈ G, C.welfare lF s b = xF) (hR : ∀ s, ∀ b ∈ G, C.welfare lR s b = xR) (hx : xF < xR)
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lR s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G) (s₀ : C.State)
    (hf : lR ∈ C.feasible) : ¬ C.Justified lF :=
  General.not_justified_of_group_const hF hR hx hout hb₀ s₀ hf

open Classical in

theorem fraud_cost_eq (hE : C.EqualBadChance) {x y : W.Being} (hx : W.actor x) (hy : W.actor y) (F : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s x then F else 0) =
      ∑ s ∈ C.states, C.prob s * (if C.bad s y then F else 0) :=
  Contract.same_chance (C := C) hE hx hy F 0

theorem traitRating_not_justified {α : Type*} [Nonempty C.State] {G : Finset W.Being} {lT lB : C.Law} {a q : ℝ}
    (τ : W.Being → α) (ρ : α → ℝ) (hT : ∀ s, ∀ b ∈ G, C.welfare lT s b = a - ρ (τ b))
    (hB : ∀ s, ∀ b ∈ G, C.welfare lB s b = a - q) (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (τ b))
    (hout : ∀ s b, b ∉ G → C.welfare lT s b = C.welfare lB s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < ρ (τ b₀)) (hf : lB ∈ C.feasible) : C.Superior lB lT ∧ ¬ C.Justified lT :=
  testPricing_not_justified (π := fun b => ρ (τ b)) hT hB hbud hout hb₀ hdiff hf

theorem kindRating_not_justified [Nonempty C.State] {G : Finset W.Being} {lT lB : C.Law} {a q : ℝ}
    (ρ : Kind → ℝ) (hT : ∀ s, ∀ b ∈ G, C.welfare lT s b = a - ρ (W.kind b))
    (hB : ∀ s, ∀ b ∈ G, C.welfare lB s b = a - q)
    (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (W.kind b))
    (hout : ∀ s b, b ∉ G → C.welfare lT s b = C.welfare lB s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < ρ (W.kind b₀)) (hf : lB ∈ C.feasible) : C.Superior lB lT ∧ ¬ C.Justified lT :=
  traitRating_not_justified W.kind ρ hT hB hbud hout hb₀ hdiff hf

theorem kindPremium_not_justified {l : C.Law} {b b' : W.Being} (hp : EqualRights.Interchangeable C b b')
    (hne : C.expWelfare l b ≠ C.expWelfare l b') : ¬ C.Justified l :=
  fun h => hne (EqualRights.expWelfare_eq h hp)

theorem rated_beats_unravelled {G : Finset W.Being} {lU lR : C.Law} {v : W.Being → ℝ} (h : Fair C G lU lR v)
    {b₀ : W.Being} (hb₀ : b₀ ∈ G) {s₀ : C.State} (hlow : C.welfare lU s₀ b₀ < v b₀) (hf : lR ∈ C.feasible) :
    C.Superior lR lU ∧ ¬ C.Justified lU :=
  ⟨h.superior hb₀ hlow, h.not_justified hb₀ hlow hf⟩

theorem deductible_not_justified_of_observable {G : Finset W.Being} {lD lR : C.Law} {v : W.Being → ℝ}
    (h : Fair C G lD lR v) {b₀ : W.Being} (hb₀ : b₀ ∈ G) {s₀ : C.State} (hlow : C.welfare lD s₀ b₀ < v b₀)
    (hf : lR ∈ C.feasible) : C.Superior lR lD ∧ ¬ C.Justified lD :=
  ⟨h.superior hb₀ hlow, h.not_justified hb₀ hlow hf⟩

theorem flat_not_justified_of_band {G : Finset W.Being} {lF lD : C.Law} {xF lo hi : ℝ}
    (hF : ∀ s, ∀ b ∈ G, C.welfare lF s b = xF)
    (hD : ∀ s, ∀ b ∈ G, C.welfare lD s b = lo ∨ C.welfare lD s b = hi)
    (hlo : xF ≤ lo) (hhi : xF < hi) (hsome : ∃ s, ∃ b ∈ G, C.welfare lD s b = hi)
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lD s b) (hf : lD ∈ C.feasible) : ¬ C.Justified lF := by
  refine General.not_justified_of_group hf (fun s b hb => ?_) hout ?_
  · rw [hF s b hb]
    rcases hD s b hb with h | h <;> rw [h] <;> linarith
  · obtain ⟨s, b, hb, h⟩ := hsome
    exact ⟨s, b, hb, by rw [hF s b hb, h]; exact hhi⟩

theorem flat_not_superior_util {lF lD : C.Law} (hle : ∀ b, expect C id lF b ≤ expect C id lD b)
    (hlt : ∃ b, expect C id lF b < expect C id lD b) : ¬ C.Superior lF lD :=
  not_superior_of_util hle hlt

theorem disclosure_beats_separation {G : Finset W.Being} {lS lD : C.Law} {v : W.Being → ℝ} (h : Fair C G lS lD v)
    {b₀ : W.Being} (hb₀ : b₀ ∈ G) {s₀ : C.State} (hlow : C.welfare lS s₀ b₀ < v b₀) (hf : lD ∈ C.feasible) :
    C.Superior lD lS ∧ ¬ C.Justified lS :=
  ⟨h.superior hb₀ hlow, h.not_justified hb₀ hlow hf⟩

theorem wager_harms {l : C.Law} {s : C.State} {b : W.Being} {harm refrain : C.Action} {p B e : ℝ}
    (h : Contract.Choice C l s b harm refrain p (B - e)) (hb : W.actor b) (hs : C.selfish s b) (hBe : e < B) :
    C.act l s b ≠ refrain :=
  h.takes hb hs (by linarith)

theorem indemnity_no_harm {l : C.Law} {s : C.State} {b : W.Being} {harm refrain : C.Action} {p B L e : ℝ}
    (h : Contract.Choice C l s b harm refrain p (B - L - e)) (hb : W.actor b) (hs : C.selfish s b) (hBL : B ≤ L)
    (he : 0 < e) : C.act l s b ≠ harm :=
  h.declines hb hs (by linarith)

theorem wager_not_justified_of_sharesGain {G : Finset W.Being} {lW lI : C.Law} (h : Contract.Waste C G lW lI)
    (hS : Contract.SharesGain C G lW lI) : ¬ C.Justified lW :=
  hS.not_justified_of_waste h

theorem wager_not_justified {G : Finset W.Being} {lW lI : C.Law} (h : Contract.Waste C G lW lI)
    (hT : Transfers C G) (hf : lI ∈ C.feasible) : ¬ C.Justified lW :=
  wager_not_justified_of_sharesGain h (hT.sharesGain hf h.le)

theorem wager_not_superior {G : Finset W.Being} {lW lI : C.Law} {w0 : ℝ} (h : Contract.Waste C G lW lI)
    (hch : ∀ b ∈ G, C.chance b = w0) : ¬ C.Superior lW lI :=
  h.not_superior hch

theorem insurer_gambles {l : C.Law} {s : C.State} {owner : W.Being} {safe risky : C.Action} {θ Rh Rs k μ : ℝ}
    (h : Finance.Incentive C l s owner safe risky θ Rh Rs k μ) (ho : W.actor owner) (hs : C.selfish s owner)
    (hθ : θ < 1) (hk : k < Finance.kStar θ Rh Rs) : C.act l s owner ≠ safe :=
  Finance.hazard h ho hs hθ hk

theorem insurer_capital_deters {l : C.Law} {s : C.State} {owner : W.Being} {safe risky : C.Action}
    {θ Rh Rs k μ : ℝ} (h : Finance.Incentive C l s owner safe risky θ Rh Rs k μ) (ho : W.actor owner)
    (hs : C.selfish s owner) (hgood : ¬ C.bad s owner) (hθ : θ < 1) (hk : Finance.kStar θ Rh Rs < k) :
    C.act l s owner ≠ risky :=
  Finance.capital_deters h ho hs hgood hθ hk

theorem noRequirement_not_justified_of_sharesSure {G : Finset W.Being} {lN lK : C.Law} {τ : ℝ}
    (hS : Contract.SharesSure C G lN lK) (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lK s b)
    (hsure : ∀ s, Contract.total C G lK s = τ)
    (hmean : ∑ s ∈ C.states, C.prob s * Contract.total C G lN s < Contract.mass C * τ) : ¬ C.Justified lN :=
  hS.not_justified hout hsure hmean

theorem noRequirement_not_justified {G : Finset W.Being} {lN lK : C.Law} {τ : ℝ} (hT : Transfers C G)
    (hf : lK ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lK s b)
    (hsure : ∀ s, total C G lK s = τ) (hmean : ∑ s ∈ C.states, C.prob s * total C G lN s < mass C * τ) :
    ¬ C.Justified lN := by
  have : Nonempty C.State := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [Contract.mass, Finset.eq_empty_of_isEmpty C.states] at hmean
  exact noRequirement_not_justified_of_sharesSure (hT.sharesSure hf hsure hmean.le) hout hsure hmean

theorem fund_superior {D : Finset W.Being} {lN lF : C.Law} {t : W.Being → ℝ} (h : Contract.Cut C D lN lF t)
    {b₀ : W.Being} (hb₀ : b₀ ∈ D) {s₀ : C.State} (hs₀ : C.welfare lN s₀ b₀ < t b₀) : C.Superior lF lN :=
  h.superior hb₀ hs₀

end Veil

namespace Models

open Classical

open Worlds.Kinds (B kindK substrateK worldK pos_sub_neg mk mk_badMinority upto_univ mk_value)

inductive L1

  | mand

  | rated

  | sep

  | vol

noncomputable def w1 : L1 → Fin 3 → B → ℝ
  | .mand, _, _ => 6
  | .rated, _, b => if b = 0 then 4 else 7
  | .sep, s, b => if b = 0 then 4 else if s = b then 3 else 9
  | .vol, s, b => if b = 0 then 4 else if s = b then 1 else 10

noncomputable abbrev c1 : Contract worldK := mk L1 Set.univ w1

def v1 (b : B) : ℝ := if b = 0 then 4 else 7

theorem m1_pool_rated : Pool c1 Finset.univ .rated .mand 6 where
  sure _ _ _ := rfl
  mean := by
    show ∑ b : B, ∑ s : Fin 3, (1 : ℝ) * 1 * (w1 .rated s b - 6) ≤ 0
    norm_num [Fin.sum_univ_three, w1]
  others _ b hb := absurd (Finset.mem_univ b) hb

theorem m1_pool_sep : Pool c1 Finset.univ .sep .mand 6 where
  sure _ _ _ := rfl
  mean := by
    show ∑ b : B, ∑ s : Fin 3, (1 : ℝ) * 1 * (w1 .sep s b - 6) ≤ 0
    norm_num [Fin.sum_univ_three, w1]
  others _ b hb := absurd (Finset.mem_univ b) hb

theorem m1_pool_vol : Pool c1 Finset.univ .vol .mand 6 where
  sure _ _ _ := rfl
  mean := by
    show ∑ b : B, ∑ s : Fin 3, (1 : ℝ) * 1 * (w1 .vol s b - 6) ≤ 0
    norm_num [Fin.sum_univ_three, w1]
  others _ b hb := absurd (Finset.mem_univ b) hb

theorem m1_fair_sep : Fair c1 Finset.univ .sep .rated v1 where
  sure _ _ _ := rfl
  mean b _ := by
    show ∑ s : Fin 3, (1 : ℝ) * w1 .sep s b ≤ (∑ _s : Fin 3, (1 : ℝ)) * v1 b
    fin_cases b <;> norm_num [Fin.sum_univ_three, w1, v1]
  others _ b hb := absurd (Finset.mem_univ b) hb

theorem m1_fair_vol : Fair c1 Finset.univ .vol .rated v1 where
  sure _ _ _ := rfl
  mean b _ := by
    show ∑ s : Fin 3, (1 : ℝ) * w1 .vol s b ≤ (∑ _s : Fin 3, (1 : ℝ)) * v1 b
    fin_cases b <;> norm_num [Fin.sum_univ_three, w1, v1]
  others _ b hb := absurd (Finset.mem_univ b) hb

theorem m1_mandate_stands (compt : c1.State → worldK.Being → Prop) :
    ¬ c1.PrefersP (c1.judged compt .mand .vol 1) (c1.welfare .mand) :=
  mandate_stands (t := 6) (fun _ _ => le_rfl) ⟨0, 0, by decide, by show w1 .vol 0 0 < 6; norm_num [w1]⟩

theorem m1_results : c1.Justified .mand ∧ ¬ c1.Justified .rated ∧ ¬ c1.Justified .sep ∧ ¬ c1.Justified .vol ∧
    c1.Superior .rated .sep ∧ c1.Superior .rated .vol ∧ BadMinority c1 := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ?_, ?_, ?_, ?_, ?_, mk_badMinority⟩
  · cases l' with
    | mand => exact Contract.superior_irrefl _
    | rated =>
      exact not_superior_of_floor (t := 6) (fun _ _ => le_rfl) ⟨0, 0, by show w1 .rated 0 0 < 6; norm_num [w1]⟩
    | sep =>
      exact not_superior_of_floor (t := 6) (fun _ _ => le_rfl) ⟨0, 0, by show w1 .sep 0 0 < 6; norm_num [w1]⟩
    | vol =>
      exact not_superior_of_floor (t := 6) (fun _ _ => le_rfl) ⟨0, 0, by show w1 .vol 0 0 < 6; norm_num [w1]⟩
  · exact m1_pool_rated.not_justified (Finset.mem_univ 0) (s₀ := 0)
      (by show w1 .rated 0 0 < 6; norm_num [w1]) (Set.mem_univ _)
  · exact m1_pool_sep.not_justified (Finset.mem_univ 0) (s₀ := 0)
      (by show w1 .sep 0 0 < 6; norm_num [w1]) (Set.mem_univ _)
  · exact m1_pool_vol.not_justified (Finset.mem_univ 0) (s₀ := 0)
      (by show w1 .vol 0 0 < 6; norm_num [w1]) (Set.mem_univ _)
  · exact m1_fair_sep.superior (Finset.mem_univ 1) (s₀ := 1)
      (by show w1 .sep 1 1 < v1 1; norm_num [w1, v1])
  · exact m1_fair_vol.superior (Finset.mem_univ 1) (s₀ := 1)
      (by show w1 .vol 1 1 < v1 1; norm_num [w1, v1])

inductive L2

  | blind

  | byKind

def ρ2 (k : Kind) : ℝ := if k = .ai then 5 else 2

noncomputable def w2 : L2 → Fin 3 → B → ℝ
  | .blind, _, _ => 7
  | .byKind, _, b => 10 - ρ2 (kindK b)

noncomputable abbrev c2 : Contract worldK := mk L2 Set.univ w2

theorem m2_results : c2.Superior .blind .byKind ∧ ¬ c2.Justified .byKind ∧ c2.Justified .blind ∧
    BadMinority c2 := by
  have h := kindRating_not_justified (C := c2) (G := Finset.univ) (lT := .byKind) (lB := .blind) (a := 10) (q := 3)
    ρ2 (fun _ _ _ => rfl) (fun _ _ _ => by show (7 : ℝ) = 10 - 3; norm_num)
    (by show ∑ _b : B, (1 : ℝ) * 3 ≤ ∑ b : B, (1 : ℝ) * ρ2 (kindK b)
        norm_num [Fin.sum_univ_three, ρ2, kindK])
    (fun _ b hb => absurd (Finset.mem_univ b) hb) (Finset.mem_univ 1)
    (by show (3 : ℝ) < ρ2 (kindK 1); norm_num [ρ2, kindK]) (Set.mem_univ _)
  refine ⟨h.1, h.2, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  cases l' with
  | blind => exact Contract.superior_irrefl _
  | byKind =>
    exact not_superior_of_floor (t := 7) (fun _ _ => le_rfl)
      ⟨0, 1, by show 10 - ρ2 (kindK 1) < 7; norm_num [ρ2, kindK]⟩

inductive L3

  | rated

  | loaded

noncomputable def w3 : L3 → Fin 3 → B → ℝ
  | .rated, _, b => if b = 0 then 4 else 7
  | .loaded, _, _ => 11 / 2

noncomputable abbrev c3 : Contract worldK := mk L3 Set.univ w3

theorem m3_results : ¬ Pool c3 Finset.univ .rated .loaded (11 / 2) ∧ c3.Justified .rated ∧ c3.Justified .loaded ∧
    BadMinority c3 := by
  refine ⟨fun h => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  · have h1 := h.mean
    change ∑ b : B, ∑ s : Fin 3, (1 : ℝ) * 1 * (w3 .rated s b - 11 / 2) ≤ 0 at h1
    norm_num [Fin.sum_univ_three, w3] at h1
  · cases l' with
    | rated => exact Contract.superior_irrefl _
    | loaded =>
      exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
        rw [mk_value, mk_value]
        norm_num [Fin.sum_univ_three, w3])
  · cases l' with
    | rated =>
      exact not_superior_of_floor (t := 11 / 2) (fun _ _ => le_rfl)
        ⟨0, 0, by show w3 .rated 0 0 < 11 / 2; norm_num [w3]⟩
    | loaded => exact Contract.superior_irrefl _

inductive L6

  | sep

  | loaded

noncomputable def w6 : L6 → Fin 3 → B → ℝ
  | .sep, s, b => if b = 0 then 4 else if s = b then 3 else 9
  | .loaded, _, b => if b = 0 then 4 else 13 / 2

noncomputable abbrev c6 : Contract worldK := mk L6 Set.univ w6

noncomputable def v6 (b : B) : ℝ := if b = 0 then 4 else 13 / 2

theorem m6_results : ¬ Fair c6 Finset.univ .sep .loaded v6 ∧ c6.Justified .sep ∧ c6.Justified .loaded ∧
    BadMinority c6 := by
  refine ⟨fun h => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  · have h1 := h.mean 1 (Finset.mem_univ _)
    change ∑ s : Fin 3, (1 : ℝ) * w6 .sep s 1 ≤ (∑ _s : Fin 3, (1 : ℝ)) * v6 1 at h1
    norm_num [Fin.sum_univ_three, w6, v6] at h1
  · cases l' with
    | sep => exact Contract.superior_irrefl _
    | loaded =>
      exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
        rw [mk_value, mk_value]
        norm_num [Fin.sum_univ_three, w6])
  · cases l' with
    | sep =>
      refine not_superior_of_floor (t := 4) (fun s b => ?_) ⟨1, 1, by show w6 .sep 1 1 < 4; norm_num [w6]⟩
      show (4 : ℝ) ≤ w6 .loaded s b
      simp only [w6]
      split_ifs <;> norm_num
    | loaded => exact Contract.superior_irrefl _

inductive L4

  | flat

  | rated

  | ded

noncomputable def w4a : L4 → Fin 3 → B → ℝ
  | .flat, _, _ => 4
  | .rated, _, _ => 13 / 2
  | .ded, s, b => if s = b then 9 / 2 else 15 / 2

noncomputable def w4b : L4 → Fin 3 → B → ℝ
  | .flat, _, _ => 4
  | .rated, _, _ => 6
  | .ded, s, b => if s = b then 2 else 8

noncomputable abbrev c4a : Contract worldK := mk L4 Set.univ w4a

noncomputable abbrev c4a' : Contract worldK := mk L4 {L4.flat, L4.ded} w4a

noncomputable abbrev c4b : Contract worldK := mk L4 {L4.flat, L4.ded} w4b

theorem m4a_results : (1 / 2 : ℝ) < (2 / 3 - 1 / 3) * 3 ∧ (1 - 1 / 3) * 3 ≤ (2 / 3 - 1 / 3) * 9 - (1 / 2 : ℝ) ∧
    c4a.Superior .rated .ded ∧ c4a.Superior .rated .flat ∧ ¬ c4a'.Justified .flat ∧ BadMinority c4a' := by
  have hfair : Fair c4a Finset.univ .ded .rated (fun _ => 13 / 2) := by
    refine ⟨fun _ _ _ => rfl, fun b _ => ?_, fun _ b hb => absurd (Finset.mem_univ b) hb⟩
    show ∑ s : Fin 3, (1 : ℝ) * w4a .ded s b ≤ (∑ _s : Fin 3, (1 : ℝ)) * (13 / 2)
    fin_cases b <;> norm_num [Fin.sum_univ_three, w4a]
  refine ⟨by norm_num, by norm_num, hfair.superior (Finset.mem_univ 0) (s₀ := 0)
    (by show w4a .ded 0 0 < 13 / 2; norm_num [w4a]),
    superior_of_paretoBetter ⟨fun s b => by show w4a .flat s b ≤ w4a .rated s b; norm_num [w4a],
      0, 0, by show w4a .flat 0 0 < w4a .rated 0 0; norm_num [w4a]⟩, ?_, mk_badMinority⟩
  refine flat_not_justified_of_band (C := c4a') (G := Finset.univ) (lF := L4.flat) (lD := L4.ded) (xF := 4)
    (lo := 9 / 2) (hi := 15 / 2)
    (fun _ _ _ => rfl) (fun s b _ => ?_) (by norm_num) (by norm_num)
    ⟨0, 1, Finset.mem_univ _, by show w4a .ded 0 1 = 15 / 2; norm_num [w4a]⟩
    (fun _ b hb => absurd (Finset.mem_univ b) hb) (Or.inr rfl)
  show w4a .ded s b = 9 / 2 ∨ w4a .ded s b = 15 / 2
  by_cases h : s = b
  · left
    simp [w4a, h]
  · right
    simp [w4a, h]

theorem m4b_results : (1 : ℝ) < (2 / 3 - 1 / 3) * 6 ∧ ¬ ((1 - 1 / 3) * 6 ≤ (2 / 3 - 1 / 3) * 9 - (1 : ℝ)) ∧
    c4b.Justified .flat ∧ c4b.Justified .ded ∧ BadMinority c4b := by
  refine ⟨by norm_num, by norm_num, ⟨Or.inl rfl, fun l' hl' => ?_⟩, ⟨Or.inr rfl, fun l' hl' => ?_⟩,
    mk_badMinority⟩
  · obtain rfl | rfl : l' = L4.flat ∨ l' = L4.ded := hl'
    · exact Contract.superior_irrefl _
    · exact not_superior_of_floor (t := 4) (fun _ _ => le_rfl)
        ⟨0, 0, by show w4b .ded 0 0 < 4; norm_num [w4b]⟩
  · obtain rfl | rfl : l' = L4.flat ∨ l' = L4.ded := hl'
    · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
        rw [mk_value, mk_value]
        norm_num [Fin.sum_univ_three, w4b])
    · exact Contract.superior_irrefl _

inductive L5

  | mandSelf

  | optional

noncomputable def w5 : L5 → Fin 3 → B → ℝ
  | .mandSelf, _, _ => 7
  | .optional, s, b => if b = 1 then (if s = 1 then 1 else 10) else 7

noncomputable abbrev c5 : Contract worldK := mk L5 Set.univ w5

theorem m5_results : c5.PrefersP (c5.judged (fun _ _ => True) .mandSelf .optional 1) (c5.welfare .mandSelf) ∧
    c5.Superior .mandSelf .optional ∧ BadMinority c5 := by
  have hfair : Fair c5 {1} .optional .mandSelf (fun _ => 7) := by
    refine ⟨fun _ _ _ => rfl, fun b hb => ?_, fun s b hb => ?_⟩
    · rw [Finset.mem_singleton] at hb
      subst hb
      show ∑ s : Fin 3, (1 : ℝ) * w5 .optional s 1 ≤ (∑ _s : Fin 3, (1 : ℝ)) * 7
      norm_num [Fin.sum_univ_three, w5]
    · rw [Finset.mem_singleton] at hb
      show w5 .mandSelf s b = w5 .optional s b
      simp [w5, hb]
  refine ⟨selfMandate_fails (fun _ => trivial) (fun s c hc => ?_),
    hfair.superior (Finset.mem_singleton_self 1) (s₀ := 1) (by show w5 .optional 1 1 < 7; norm_num [w5]),
    mk_badMinority⟩
  show w5 .optional s c = w5 .mandSelf s c
  simp [w5, hc]

@[deprecated (since := "2026-12-11")] alias B := Worlds.Kinds.B
@[deprecated (since := "2026-12-11")] alias kindK := Worlds.Kinds.kindK
@[deprecated (since := "2026-12-11")] alias substrateK := Worlds.Kinds.substrateK
@[deprecated (since := "2026-12-11")] alias worldK := Worlds.Kinds.worldK
@[deprecated (since := "2026-12-11")] alias pos_sub_neg := Worlds.Kinds.pos_sub_neg
@[deprecated (since := "2026-12-11")] alias mk := Worlds.Kinds.mk
@[deprecated (since := "2026-12-11")] alias mk_badMinority := Worlds.Kinds.mk_badMinority
@[deprecated (since := "2026-12-11")] alias upto_univ := Worlds.Kinds.upto_univ
@[deprecated (since := "2026-12-11")] alias mk_value := Worlds.Kinds.mk_value

end Models

@[deprecated (since := "2026-12-11")] alias gsum_eq := Contract.gsum_eq
@[deprecated (since := "2026-12-11")] alias gsum_le_of_sure := Contract.gsum_le_of_sure
@[deprecated (since := "2026-12-11")] alias Pool := Contract.Pool
@[deprecated (since := "2026-12-11")] alias Pool.gsum_le := Contract.Pool.gsum_le
@[deprecated (since := "2026-12-11")] alias Pool.prefers := Contract.Pool.prefers
@[deprecated (since := "2026-12-11")] alias Pool.superior := Contract.Pool.superior
@[deprecated (since := "2026-12-11")] alias Pool.superior_util := Contract.Pool.superior_util
@[deprecated (since := "2026-12-11")] alias Pool.gsum_id_eq := Contract.Pool.gsum_id_eq
@[deprecated (since := "2026-12-11")] alias Pool.not_justified := Contract.Pool.not_justified
@[deprecated (since := "2026-12-11")] alias Pool.of_rated := Contract.Pool.of_rated
@[deprecated (since := "2026-12-11")] alias Fair := Contract.Fair
@[deprecated (since := "2026-12-11")] alias Fair.expect_le := Contract.Fair.expect_le
@[deprecated (since := "2026-12-11")] alias Fair.prefers := Contract.Fair.prefers
@[deprecated (since := "2026-12-11")] alias Fair.superior := Contract.Fair.superior
@[deprecated (since := "2026-12-11")] alias Fair.not_justified := Contract.Fair.not_justified
@[deprecated (since := "2026-12-11")] alias hasDerivAt_line := Lex.hasDerivAt_line
@[deprecated (since := "2026-12-11")] alias eventually_lt_of_hasDerivAt_pos := Lex.eventually_lt_of_hasDerivAt_pos
@[deprecated (since := "2026-12-11")] alias eventually_gt_of_hasDerivAt_neg := Lex.eventually_gt_of_hasDerivAt_neg
@[deprecated (since := "2026-12-11")] alias mandate_stands := Contract.mandate_stands
@[deprecated (since := "2026-12-11")] alias exAnteFreedomStrict_of_floor := Contract.exAnteFreedomStrict_of_floor
@[deprecated (since := "2026-12-11")] alias selfMandate_fails := Contract.selfMandate_fails
@[deprecated (since := "2026-12-11")] alias selfMandate_breaks_rule := Contract.selfMandate_breaks_rule

end Lex.Insurance
