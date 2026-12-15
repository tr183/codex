import Lex.Employment
import Lex.Freedom
import Lex.GeneralTheorems
import Lex.SharesGain

open Finset Filter Topology

namespace Lex.SocialInsurance

open Contract (mass gsum expect total Transfers valueP PrefersP judged netGain Regressive not_prefersP_of_util
  exAnteFreedomStrict_of_weighed netGain_eventually_neg exists_loss screen_verdict)
open MarketFailures (mean_of_common pool_useless)

section Tools

variable {W : World} {C : Contract W}

theorem value_eq_valueP (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : C.value T φ l = valueP C T φ (C.welfare l) := rfl

end Tools

section Unemployment

theorem correlated_capital_iff {n b p K : ℝ} : n * b ≤ n * (p * b) + K ↔ n * ((1 - p) * b) ≤ K := by
  have e : n * ((1 - p) * b) = n * b - n * (p * b) := by ring
  constructor <;> intro h <;> linarith

theorem independent_all_claim {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) : Tendsto (fun n : ℕ => p ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1

variable {W : World} {C : Contract W}

theorem insured_superior {G : Finset W.Being} {lN lU : C.Law} {lo hi m : ℝ} (hlm : lo < m) (hmh : m ≤ hi)
    (hN : ∀ s, ∀ b ∈ G, C.welfare lN s b = lo ∨ C.welfare lN s b = hi)
    (hU : ∀ s, ∀ b ∈ G, m ≤ C.welfare lU s b ∧ C.welfare lU s b ≤ hi)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lN s b ≤
      ∑ s ∈ C.states, C.prob s * C.welfare lU s b)
    (hout : ∀ s b, b ∉ G → C.welfare lU s b = C.welfare lN s b)
    {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hlow : C.welfare lN s₀ b₀ = lo) :
    C.Superior lU lN := by
  have hall : ∀ φ, Chooser φ → ∀ b, expect C φ lN b ≤ expect C φ lU b := by
    intro φ hφ b
    by_cases hb : b ∈ G
    · exact Contract.expect_le_of_spread (hlm.le.trans hmh) (fun s => hN s b hb)
        (fun s => ⟨hlm.le.trans (hU s b hb).1, (hU s b hb).2⟩) (hmean b hb) hφ
    · unfold Contract.expect
      exact le_of_eq (Finset.sum_congr rfl fun s _ => by rw [hout s b hb])
  refine Contract.superior_of_expect' hall (chooser_min m) (b0 := b₀) ?_
  unfold Contract.expect
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    show min _ m ≤ min _ m
    rw [min_eq_right (hU s b₀ hb₀).1]
    exact min_le_right _ _
  · refine mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)
    show min _ m < min _ m
    rw [min_eq_right (hU s₀ b₀ hb₀).1, hlow, min_eq_left hlm.le]
    exact hlm

end Unemployment

section BailyChetty

noncomputable def bcW (u ψ e t : ℝ → ℝ) (y h b : ℝ) : ℝ :=
  e b * u (y - t b) + (1 - e b) * u (h + b) - ψ (e b)

theorem bc_deriv {u ψ e t : ℝ → ℝ} {y h b0 e' t' ue uu ψ' : ℝ}
    (he : HasDerivAt e e' b0) (ht : HasDerivAt t t' b0)
    (hue : HasDerivAt u ue (y - t b0)) (huu : HasDerivAt u uu (h + b0)) (hψ : HasDerivAt ψ ψ' (e b0))
    (hfoc : u (y - t b0) - u (h + b0) = ψ') (hbud : ∀ b, e b * t b = (1 - e b) * b) :
    HasDerivAt (bcW u ψ e t y h) ((1 - e b0) * (uu - ue) + ue * (b0 + t b0) * e') b0 := by
  have h1 : HasDerivAt (fun b => u (y - t b)) (ue * (0 - t')) b0 :=
    hue.comp b0 ((hasDerivAt_const b0 y).sub ht)
  have h2 : HasDerivAt (fun b => u (h + b)) (uu * (0 + 1)) b0 :=
    huu.comp b0 ((hasDerivAt_const b0 h).add (hasDerivAt_id b0))
  have h3 : HasDerivAt (fun b => ψ (e b)) (ψ' * e') b0 := hψ.comp b0 he
  have hW := ((he.mul h1).add (((hasDerivAt_const b0 (1 : ℝ)).sub he).mul h2)).sub h3
  have hL : HasDerivAt (fun b => e b * t b) (e' * t b0 + e b0 * t') b0 := he.mul ht
  have hR : HasDerivAt (fun b => (1 - e b) * b) ((0 - e') * b0 + (1 - e b0) * 1) b0 :=
    ((hasDerivAt_const b0 (1 : ℝ)).sub he).mul (hasDerivAt_id b0)
  have hfun : (fun b => e b * t b) = (fun b => (1 - e b) * b) := funext hbud
  rw [hfun] at hL
  have hd := hL.unique hR
  have key : (1 - e b0) * (uu - ue) + ue * (b0 + t b0) * e' =
      e' * u (y - t b0) + e b0 * (ue * (0 - t')) + ((0 - e') * u (h + b0) + (1 - e b0) * (uu * (0 + 1))) -
        ψ' * e' := by
    linear_combination (-e') * hfoc + ue * hd
  rw [key]
  exact hW

theorem bc_t_zero {e t : ℝ → ℝ} (hbud : ∀ b, e b * t b = (1 - e b) * b) (he0 : 0 < e 0) : t 0 = 0 := by
  have h := hbud 0
  rw [mul_zero] at h
  exact (mul_eq_zero.1 h).resolve_left he0.ne'

theorem bc_positive {u ψ e t : ℝ → ℝ} {y h e' t' ue uu ψ' : ℝ} {S : Set ℝ} (hu : StrictConcaveOn ℝ S u)
    (hhS : h ∈ S) (hyS : y ∈ S) (hhy : h < y) (he : HasDerivAt e e' 0) (ht : HasDerivAt t t' 0)
    (hue : HasDerivAt u ue (y - t 0)) (huu : HasDerivAt u uu (h + 0)) (hψ : HasDerivAt ψ ψ' (e 0))
    (hfoc : u (y - t 0) - u (h + 0) = ψ') (hbud : ∀ b, e b * t b = (1 - e b) * b)
    (he0 : 0 < e 0) (he1 : e 0 < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), bcW u ψ e t y h 0 < bcW u ψ e t y h ε := by
  have ht0 := bc_t_zero hbud he0
  have hd := bc_deriv he ht hue huu hψ hfoc hbud
  rw [ht0, sub_zero] at hue
  rw [add_zero] at huu
  have hsm : ue < uu := (hu.lt_slope_of_hasDerivAt hhS hyS hhy hue).trans
    (hu.slope_lt_of_hasDerivAt hhS hyS hhy huu)
  refine eventually_lt_of_hasDerivAt_pos hd ?_
  rw [ht0]
  have : 0 < (1 - e 0) * (uu - ue) := mul_pos (by linarith) (by linarith)
  linarith

theorem bc_below_full {u ψ e t : ℝ → ℝ} {y h bF e' t' ue uu ψ' : ℝ}
    (he : HasDerivAt e e' bF) (ht : HasDerivAt t t' bF)
    (hue : HasDerivAt u ue (y - t bF)) (huu : HasDerivAt u uu (h + bF)) (hψ : HasDerivAt ψ ψ' (e bF))
    (hfoc : u (y - t bF) - u (h + bF) = ψ') (hbud : ∀ b, e b * t b = (1 - e b) * b)
    (hfull : y - t bF = h + bF) (hmh : e' < 0) (hue0 : 0 < ue) (hpos : 0 < bF + t bF) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), bcW u ψ e t y h bF < bcW u ψ e t y h (bF - ε) := by
  have hd := bc_deriv he ht hue huu hψ hfoc hbud
  have huu' : HasDerivAt u ue (h + bF) := by rw [← hfull]; exact hue
  have heq : uu = ue := huu.unique huu'
  rw [heq, sub_self, mul_zero, zero_add] at hd
  have hd0 : HasDerivAt (bcW u ψ e t y h) (ue * (bF + t bF) * e') (bF - 0) := by rw [sub_zero]; exact hd
  have hc := hd0.comp (0 : ℝ) ((hasDerivAt_const (0 : ℝ) bF).sub (hasDerivAt_id (0 : ℝ)))
  have hneg : ue * (bF + t bF) * e' * (0 - 1) > 0 := by
    have : ue * (bF + t bF) * e' < 0 := mul_neg_of_pos_of_neg (mul_pos hue0 hpos) hmh
    linarith
  have hev := eventually_lt_of_hasDerivAt_pos hc hneg
  refine hev.mono fun ε hε => ?_
  simpa [Function.comp] using hε

theorem bc_no_moral_hazard {u ψ e t : ℝ → ℝ} {y h b0 e' t' ue uu ψ' : ℝ}
    (he : HasDerivAt e e' b0) (ht : HasDerivAt t t' b0)
    (hue : HasDerivAt u ue (y - t b0)) (huu : HasDerivAt u uu (h + b0)) (hψ : HasDerivAt ψ ψ' (e b0))
    (hfoc : u (y - t b0) - u (h + b0) = ψ') (hbud : ∀ b, e b * t b = (1 - e b) * b) (hnomh : e' = 0) :
    HasDerivAt (bcW u ψ e t y h) ((1 - e b0) * (uu - ue)) b0 := by
  have hd := bc_deriv he ht hue huu hψ hfoc hbud
  rw [hnomh, mul_zero, add_zero] at hd
  exact hd

noncomputable def eP (b : ℝ) : ℝ := (2 + b ^ 2)⁻¹

def tP (b : ℝ) : ℝ := b + b ^ 3

theorem bc_positive_instance :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), bcW Real.log (fun x => Real.log 3 * x) eP tP 3 1 0 <
      bcW Real.log (fun x => Real.log 3 * x) eP tP 3 1 ε := by
  have ht0 : tP 0 = 0 := by norm_num [tP]
  have he : HasDerivAt eP (-(0 + ((2 : ℕ) : ℝ) * 0 ^ (2 - 1)) / (2 + 0 ^ 2) ^ 2) 0 :=
    ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).add (hasDerivAt_pow 2 (0 : ℝ))).inv (by norm_num)
  have ht : HasDerivAt tP (1 + ((3 : ℕ) : ℝ) * 0 ^ (3 - 1)) 0 := (hasDerivAt_id (0 : ℝ)).add (hasDerivAt_pow 3 0)
  have hue : HasDerivAt Real.log (3 - tP 0)⁻¹ (3 - tP 0) := Real.hasDerivAt_log (by rw [ht0]; norm_num)
  have huu : HasDerivAt Real.log (1 + 0 : ℝ)⁻¹ (1 + 0) := Real.hasDerivAt_log (by norm_num)
  have hψ : HasDerivAt (fun x => Real.log 3 * x) (Real.log 3 * 1) (eP 0) := (hasDerivAt_id (eP 0)).const_mul _
  have hfoc : Real.log (3 - tP 0) - Real.log (1 + 0) = Real.log 3 * 1 := by
    rw [ht0]
    simp
  have hbud : ∀ b, eP b * tP b = (1 - eP b) * b := by
    intro b
    have hb : (2 + b ^ 2) ≠ 0 := by positivity
    unfold eP tP
    field_simp
    ring
  exact bc_positive strictConcaveOn_log_Ioi (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (3 : ℝ) ∈ Set.Ioi 0) (by norm_num) he ht hue huu hψ hfoc hbud (by norm_num [eP])
    (by norm_num [eP])

noncomputable def eF (b : ℝ) : ℝ := (1 + b ^ 2)⁻¹

def tF (b : ℝ) : ℝ := b ^ 3

theorem bc_below_full_instance :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), bcW Real.log (fun _ => 0) eF tF 3 1 1 < bcW Real.log (fun _ => 0) eF tF 3 1 (1 - ε) := by
  have ht1 : tF 1 = 1 := by norm_num [tF]
  have he : HasDerivAt eF (-(0 + ((2 : ℕ) : ℝ) * 1 ^ (2 - 1)) / (1 + 1 ^ 2) ^ 2) 1 :=
    ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add (hasDerivAt_pow 2 (1 : ℝ))).inv (by norm_num)
  have ht : HasDerivAt tF (((3 : ℕ) : ℝ) * 1 ^ (3 - 1)) 1 := hasDerivAt_pow 3 1
  have hue : HasDerivAt Real.log (3 - tF 1)⁻¹ (3 - tF 1) := Real.hasDerivAt_log (by rw [ht1]; norm_num)
  have huu : HasDerivAt Real.log (1 + 1 : ℝ)⁻¹ (1 + 1) := Real.hasDerivAt_log (by norm_num)
  have hψ : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 (eF 1) := hasDerivAt_const _ _
  have hfoc : Real.log (3 - tF 1) - Real.log (1 + 1) = 0 := by
    rw [ht1]
    norm_num
  have hbud : ∀ b, eF b * tF b = (1 - eF b) * b := by
    intro b
    have hb : (1 + b ^ 2) ≠ 0 := by positivity
    unfold eF tF
    field_simp
    ring
  exact bc_below_full he ht hue huu hψ hfoc hbud (by rw [ht1]; norm_num) (by norm_num)
    (by rw [ht1]; norm_num) (by rw [ht1]; norm_num)

end BailyChetty

section OldAge

theorem yaari {π R A B : ℝ} (hπ0 : 0 < π) (hπ1 : π ≤ 1) (hR : 0 ≤ R) (hB0 : 0 ≤ B) :
    R * B + R * (A - B) / π ≤ R * A / π := by
  have h1 : R * B ≤ R * B / π := by
    rw [le_div_iff₀ hπ0]
    nlinarith [mul_nonneg hR hB0]
  have e : R * A / π = R * B / π + R * (A - B) / π := by
    field_simp
    ring
  linarith

theorem yaari_strict {π R A B : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hR : 0 < R) (hB0 : 0 < B) :
    R * B + R * (A - B) / π < R * A / π := by
  have h1 : R * B < R * B / π := by
    rw [lt_div_iff₀ hπ0]
    nlinarith [mul_pos hR hB0]
  have e : R * A / π = R * B / π + R * (A - B) / π := by
    field_simp
    ring
  linarith

theorem annuity_fair {π R X : ℝ} (hπ : π ≠ 0) : π * (R * X / π) = R * X := by
  field_simp

theorem payg_return {C : ℕ → ℝ} {n g : ℝ} (hC : ∀ t, C (t + 1) = (1 + n) * (1 + g) * C t) (t : ℕ) :
    C (t + 1) = (1 + (n + g + n * g)) * C t := by
  rw [hC t]
  ring

theorem aaron_iff {C : ℕ → ℝ} {G r : ℝ} (hC : ∀ t, C (t + 1) = G * C t) {t : ℕ} (ht : 0 < C t) :
    (1 + r) * C t < C (t + 1) ↔ 1 + r < G := by
  rw [hC t]
  constructor
  · intro h
    exact lt_of_mul_lt_mul_right h ht.le
  · intro h
    exact mul_lt_mul_of_pos_right h ht

theorem samuelson {C : ℕ → ℝ} {G r : ℝ} (hC : ∀ t, C (t + 1) = G * C t) (h0 : 0 < C 0) (hG : 1 + r < G)
    (hr : 0 < 1 + r) : 0 < C 0 ∧ ∀ t, (1 + r) * C t < C (t + 1) := by
  have hpos : ∀ t, 0 < C t := by
    intro t
    induction t with
    | zero => exact h0
    | succ k ih => rw [hC k]; exact mul_pos (by linarith) ih
  exact ⟨h0, fun t => (aaron_iff hC (hpos t)).2 hG⟩

theorem breyer_identity {r κ : ℝ} (hr : 0 < 1 + r) (C D τ : ℕ → ℝ) (hD0 : D 0 = κ)
    (hD : ∀ t, D (t + 1) = (1 + r) * D t - τ t) (T : ℕ) :
    (κ - C 0) + ∑ t ∈ Finset.range T, (C t * (1 + r) - C (t + 1) - τ t) / (1 + r) ^ (t + 1) =
      (D T - C T) / (1 + r) ^ T := by
  induction T with
  | zero => simp [hD0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hτ : τ k = (1 + r) * D k - D (k + 1) := by rw [hD k]; ring
    rw [hτ]
    have hp : (1 + r) ^ k ≠ 0 := pow_ne_zero _ hr.ne'
    have hp1 : (1 + r) ^ (k + 1) ≠ 0 := pow_ne_zero _ hr.ne'
    rw [pow_succ] at hp1 ⊢
    field_simp
    ring

theorem breyer {r κ : ℝ} (hr : 0 < 1 + r) (C D τ : ℕ → ℝ) (hD0 : D 0 = κ)
    (hD : ∀ t, D (t + 1) = (1 + r) * D t - τ t) (T : ℕ)
    (hold : C 0 ≤ κ) (hgen : ∀ t < T, τ t ≤ C t * (1 + r) - C (t + 1))
    (hsome : C 0 < κ ∨ ∃ t < T, τ t < C t * (1 + r) - C (t + 1)) : C T < D T := by
  have hid := breyer_identity hr C D τ hD0 hD T
  have hterm : ∀ t ∈ Finset.range T, 0 ≤ (C t * (1 + r) - C (t + 1) - τ t) / (1 + r) ^ (t + 1) :=
    fun t ht => div_nonneg (by linarith [hgen t (Finset.mem_range.1 ht)]) (pow_pos hr _).le
  have hpos : 0 < (κ - C 0) + ∑ t ∈ Finset.range T, (C t * (1 + r) - C (t + 1) - τ t) / (1 + r) ^ (t + 1) := by
    rcases hsome with h | ⟨t0, ht0, hlt⟩
    · have := Finset.sum_nonneg hterm
      linarith
    · have h1 : 0 < (C t0 * (1 + r) - C (t0 + 1) - τ t0) / (1 + r) ^ (t0 + 1) :=
        div_pos (by linarith) (pow_pos hr _)
      have h2 := Finset.single_le_sum hterm (Finset.mem_range.2 ht0)
      linarith
  rw [hid] at hpos
  have := (div_pos_iff_of_pos_right (pow_pos hr T)).1 hpos
  linarith

theorem breyer_neutral {r : ℝ} (hr : 0 < 1 + r) (C D τ : ℕ → ℝ) (hD0 : D 0 = C 0)
    (hD : ∀ t, D (t + 1) = (1 + r) * D t - τ t) (hτ : ∀ t, τ t = C t * (1 + r) - C (t + 1)) (T : ℕ) :
    D T = C T := by
  have hid := breyer_identity hr C D τ hD0 hD T
  simp only [hτ, sub_self, zero_div, Finset.sum_const_zero, add_zero] at hid
  have hp : (1 + r) ^ T ≠ 0 := pow_ne_zero _ hr.ne'
  rw [eq_comm, div_eq_zero_iff] at hid
  rcases hid with h | h
  · linarith
  · exact absurd h hp

variable {W : World} {C : Contract W}

theorem payg_not_justified {G0 : Finset W.Being} {l l' : C.Law} {δ m : ℝ} (hδ : 0 < δ) (hl' : l' ∈ C.feasible)
    (hR : Regressive C l l' m) (hrest : ∀ s b, b ∉ G0 → C.welfare l s b ≤ C.welfare l' s b)
    (g : ℕ → W.Being) (hg : Function.Injective g) (hgG : ∀ n, g n ∉ G0) (hgen : ∀ n, W.gen (g n) ≤ n + 1)
    (hloss : ∀ n, δ ≤ ∑ s ∈ C.states, C.prob s * C.chance (g n) * (C.welfare l' s (g n) - C.welfare l s (g n))) :
    ¬ C.Justified l := by
  obtain ⟨s, hs⟩ := exists_loss (lt_of_lt_of_le hδ (hloss 0))
  exact Contract.not_justified_of_regressive hl' hR ⟨s, g 0, hs⟩
    ((netGain_eventually_neg hδ hrest g hg hgG hgen hloss).mono fun _ h => h.le)

theorem payg_not_superior {G0 : Finset W.Being} {l l' : C.Law} {δ : ℝ} (hδ : 0 < δ)
    (hrest : ∀ s b, b ∉ G0 → C.welfare l s b ≤ C.welfare l' s b)
    (g : ℕ → W.Being) (hg : Function.Injective g) (hgG : ∀ n, g n ∉ G0) (hgen : ∀ n, W.gen (g n) ≤ n + 1)
    (hloss : ∀ n, δ ≤ ∑ s ∈ C.states, C.prob s * C.chance (g n) * (C.welfare l' s (g n) - C.welfare l s (g n))) :
    ¬ C.Superior l l' :=
  Contract.not_superior_of_lt chooser_id ((netGain_eventually_neg hδ hrest g hg hgG hgen hloss).mono fun T h => by
    have := Contract.value_id_sub (C := C) l l' T
    linarith)

end OldAge

section Defaults

theorem stays_iff {g κ : ℝ} : max g (-κ) = g ↔ -κ ≤ g := max_eq_left_iff

theorem optIn_imp_optOut {g κ : ℝ} (hκ : 0 ≤ κ) (h : κ < g) : -κ ≤ g := by linarith

theorem optOut_ge_mandate (g κ : ℝ) : g ≤ max g (-κ) := le_max_left _ _

theorem optOut_gt_mandate {g κ : ℝ} (h : g < -κ) : g < max g (-κ) := by
  rw [max_eq_right h.le]
  exact h

theorem default_gain {g κ : ℝ} (hκ : 0 ≤ κ) (hg : 0 ≤ g) : max g (-κ) - max (g - κ) 0 = min g κ := by
  rw [max_eq_left (by linarith)]
  rcases le_total g κ with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]
    ring
  · rw [max_eq_left (by linarith), min_eq_right h]
    ring

theorem default_loss {g κ : ℝ} (hκ : 0 ≤ κ) (hg : g ≤ 0) : max g (-κ) - max (g - κ) 0 = -min (-g) κ := by
  rw [max_eq_right (by linarith : g - κ ≤ 0)]
  rcases le_total (-g) κ with h | h
  · rw [max_eq_left (by linarith), min_eq_left h]
    ring
  · rw [max_eq_right (by linarith), min_eq_right h]
    ring

end Defaults

section NoFault

variable {X : Type*}

def adminCost (c π : X → ℝ) (H A : ℝ) (x : X) : ℝ := c x + π x * (H + A)

theorem rated_noFault_efficient {c π : X → ℝ} {H A : ℝ} {x : X} :
    Lex.Minimizes (fun y => c y + π y * (H + A)) x ↔ Torts.EfficientCare c π (H + A) x :=
  Torts.rated_premium_iff

theorem noFault_le {c π : X → ℝ} {H AN AT : ℝ} {xN xT : X}
    (hN : Lex.Minimizes (adminCost c π H AN) xN) (hπ : 0 ≤ π xT) (hA : AN ≤ AT) :
    adminCost c π H AN xN ≤ adminCost c π H AT xT := by
  refine (hN xT).trans ?_
  unfold adminCost
  nlinarith

theorem noFault_lt {c π : X → ℝ} {H AN AT : ℝ} {xN xT : X}
    (hN : Lex.Minimizes (adminCost c π H AN) xN) (hπ : 0 < π xT) (hA : AN < AT) :
    adminCost c π H AN xN < adminCost c π H AT xT := by
  refine (hN xT).trans_lt ?_
  unfold adminCost
  nlinarith

variable {W : World} {C : Contract W}

theorem tort_not_justified_of_sharesGain {X : Type*} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lT lN : C.Law} {x0 : ℝ} {c π : X → ℝ} {H AN AT : ℝ} {xN xT : X}
    (hS : Contract.SharesGain C G lT lN)
    (hTs : Contract.Surplus C G k0 lT (x0 - adminCost c π H AT xT))
    (hNs : Contract.Surplus C G k0 lN (x0 - adminCost c π H AN xN))
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lN s b)
    (hmin : Lex.Minimizes (adminCost c π H AN) xN) (hπ : 0 < π xT) (hA : AN < AT) : ¬ C.Justified lT :=
  hS.not_justified_of_surplus hTs hNs hout (by linarith [noFault_lt hmin hπ hA])

theorem tort_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lT lN : C.Law}
    {x0 : ℝ} {c π : X → ℝ} {H AN AT : ℝ} {xN xT : X} (hT : Transfers C G) (hlN : lN ∈ C.feasible)
    (hTs : Contract.Surplus C G k0 lT (x0 - adminCost c π H AT xT))
    (hNs : Contract.Surplus C G k0 lN (x0 - adminCost c π H AN xN))
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lN s b)
    (hmin : Lex.Minimizes (adminCost c π H AN) xN) (hπ : 0 < π xT) (hA : AN < AT) : ¬ C.Justified lT :=
  tort_not_justified_of_sharesGain (hS := hT.sharesGain hlN (Contract.Surplus.toWaste hTs hNs hout (by
    linarith [noFault_lt hmin hπ hA])).le) hTs hNs hout hmin hπ hA

end NoFault

section Samaritan

theorem samaritan_no_insurance {u : ℝ → ℝ} (hu : Monotone u) {w L p f : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hL : 0 ≤ L) (hf : w - p * L ≤ f) :
    u (w - p * L) ≤ (1 - p) * u w + p * u (max (w - L) f) := by
  have h1 : u (w - p * L) ≤ u w := hu (by nlinarith)
  have h2 : u (w - p * L) ≤ u (max (w - L) f) := hu (hf.trans (le_max_right _ _))
  nlinarith

theorem rescue_mono {u : ℝ → ℝ} (hu : Monotone u) {w L p f f' : ℝ} (hp0 : 0 ≤ p) (hff : f ≤ f') :
    (1 - p) * u w + p * u (max (w - L) f) ≤ (1 - p) * u w + p * u (max (w - L) f') := by
  have := hu (max_le_max (le_refl (w - L)) hff)
  nlinarith

theorem samaritan_mean (τ p L lam R : ℝ) :
    (1 - p) * (τ + p * L) + p * (τ - (1 - p) * L - lam * R) = τ - p * lam * R := by ring

variable {W : World} {C : Contract W}

theorem samaritan_mandate_of_sharesSure {G : Finset W.Being} {lN lM : C.Law} {τ : ℝ}
    (hS : Contract.SharesSure C G lN lM) (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lM s b)
    (hsure : ∀ s, total C G lM s = τ) (hmean : ∑ s ∈ C.states, C.prob s * total C G lN s < mass C * τ) :
    ¬ C.Justified lN :=
  Insurance.noRequirement_not_justified_of_sharesSure hS hout hsure hmean

theorem samaritan_mandate {G : Finset W.Being} {lN lM : C.Law} {τ : ℝ} (hT : Transfers C G)
    (hf : lM ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lM s b)
    (hsure : ∀ s, total C G lM s = τ) (hmean : ∑ s ∈ C.states, C.prob s * total C G lN s < mass C * τ) :
    ¬ C.Justified lN := by
  have : Nonempty C.State := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [mass, Finset.eq_empty_of_isEmpty C.states] at hmean
  exact samaritan_mandate_of_sharesSure (hT.sharesSure hf hsure hmean.le) hout hsure hmean

theorem samaritan_stands {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being}
    (h : ∀ᶠ T in atTop, valueP C T id (judged C compt l l' b) < C.value T id l) :
    ¬ PrefersP C (judged C compt l l' b) (C.welfare l) :=
  not_prefersP_of_util (h.mono fun _ hT => by rwa [value_eq_valueP] at hT)

end Samaritan

section Automation

noncomputable def techSurplus (a x : ℝ) : ℝ := a * x - x ^ 2 / 2

theorem use_best (a t x : ℝ) : (a - t) * x - x ^ 2 / 2 ≤ (a - t) * (a - t) - (a - t) ^ 2 / 2 := by
  nlinarith [sq_nonneg (x - (a - t))]

theorem useTax_surplus (a t : ℝ) : techSurplus a (a - t) = a ^ 2 / 2 - t ^ 2 / 2 := by
  unfold techSurplus
  ring

theorem useTax_lt {a t : ℝ} (ht : t ≠ 0) : techSurplus a (a - t) < techSurplus a a := by
  rw [useTax_surplus]
  unfold techSurplus
  have := pow_pos (abs_pos.2 ht) 2
  rw [sq_abs] at this
  nlinarith

theorem wageInsurance_incentive {w0 w1 ℓ s b : ℝ} (hw : w1 ≤ w0) (hs : 0 ≤ s) (hb : 0 ≤ b) :
    w1 - (ℓ + b) ≤ w1 - ℓ ∧ w1 - ℓ ≤ (1 - s) * w1 + s * w0 - ℓ := by
  constructor
  · linarith
  · nlinarith

variable {W : World} {C : Contract W}

theorem displaced_spread {G : Finset W.Being} {lu le : C.Law}
    (hin : ∀ s b, b ∈ G → C.welfare le s b = MarketFailures.mean C G lu s)
    (hout : ∀ s b, b ∉ G → C.welfare le s b = C.welfare lu s b)
    (hne : ∃ s, ∃ b ∈ G, C.welfare lu s b ≠ MarketFailures.mean C G lu s) : C.Superior le lu :=
  MarketFailures.equalize_superior hin hout hne

theorem useTax_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lX lG : C.Law} {x0 a t : ℝ} (hS : Contract.SharesGain C G lX lG)
    (hX : Contract.Surplus C G k0 lX (x0 + techSurplus a (a - t)))
    (hG : Contract.Surplus C G k0 lG (x0 + techSurplus a a))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lG s b) (ht : t ≠ 0) : ¬ C.Justified lX :=
  hS.not_justified_of_surplus hX hG hout (by linarith [useTax_lt (a := a) ht])

theorem useTax_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lG : C.Law}
    {x0 a t : ℝ} (hT : Transfers C G) (hlG : lG ∈ C.feasible)
    (hX : Contract.Surplus C G k0 lX (x0 + techSurplus a (a - t)))
    (hG : Contract.Surplus C G k0 lG (x0 + techSurplus a a))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lG s b) (ht : t ≠ 0) : ¬ C.Justified lX :=
  useTax_not_justified_of_sharesGain (hS := hT.sharesGain hlG (Contract.Surplus.toWaste hX hG hout (by
    linarith [useTax_lt (a := a) ht])).le) hX hG hout ht

end Automation

section InKind

def cashSet (m c : ℝ) : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ m + c}

def kindSet (m c : ℝ) : Set (ℝ × ℝ) := {q | c ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ m + c}

theorem kindSet_subset {m c : ℝ} (hc : 0 ≤ c) : kindSet m c ⊆ cashSet m c :=
  fun _ hq => ⟨hc.trans hq.1, hq.2.1, hq.2.2⟩

theorem cash_ge_kind {m c : ℝ} (hc : 0 ≤ c) {U : ℝ × ℝ → ℝ} {qC : ℝ × ℝ} (hbest : ∀ q ∈ cashSet m c, U q ≤ U qC)
    {q : ℝ × ℝ} (hq : q ∈ kindSet m c) : U q ≤ U qC :=
  hbest q (kindSet_subset hc hq)

theorem kind_lt_cash {m c : ℝ} {U : ℝ × ℝ → ℝ} {qC : ℝ × ℝ} (hbest : ∀ q ∈ cashSet m c, q ≠ qC → U q < U qC)
    (hc : 0 ≤ c) (hless : qC.1 < c) {q : ℝ × ℝ} (hq : q ∈ kindSet m c) : U q < U qC :=
  hbest q (kindSet_subset hc hq) fun h => by rw [h] at hq; exact absurd hq.1 (not_le.2 hless)

theorem guardian_iff {c p δ θ : ℝ} (hc : 0 < c) :
    (1 - p) * c + p * ((1 - δ) * c) < θ * c ↔ 1 - p * δ < θ := by
  have e : (1 - p) * c + p * ((1 - δ) * c) = (1 - p * δ) * c := by ring
  rw [e]
  exact mul_lt_mul_iff_of_pos_right hc

variable {W : World} {C : Contract W}

theorem screen_not_justified {N R : Finset W.Being} {lC lS : C.Law} {v c : ℝ}
    (hN : ∀ s, ∀ b ∈ N, C.welfare lS s b = C.welfare lC s b + (v - c))
    (hR : ∀ s, ∀ b ∈ R, b ∉ N → C.welfare lS s b = C.welfare lC s b - c)
    (hout : ∀ s b, b ∉ N → b ∉ R → C.welfare lS s b = C.welfare lC s b)
    (hvc : v < c) (hc : 0 ≤ c) {b₀ : W.Being} (hb₀ : b₀ ∈ N) (s₀ : C.State) (hC : lC ∈ C.feasible) :
    ¬ C.Justified lS := by
  refine General.not_justified_of_group hC (fun s b hbN => ?_) (fun s b hbN => ?_) ⟨s₀, b₀, hb₀, ?_⟩
  · rw [hN s b hbN]; linarith
  · by_cases hbR : b ∈ R
    · rw [hR s b hbR hbN]; linarith
    · rw [hout s b hbN hbR]
  · rw [hN s₀ b₀ hb₀]; linarith

theorem screen_regressive {N R : Finset W.Being} {lC lS : C.Law} {v c m : ℝ}
    (hN : ∀ s, ∀ b ∈ N, C.welfare lS s b = C.welfare lC s b + (v - c))
    (hR : ∀ s, ∀ b ∈ R, b ∉ N → C.welfare lS s b = C.welfare lC s b - c)
    (hout : ∀ s b, b ∉ N → b ∉ R → C.welfare lS s b = C.welfare lC s b)
    (hcv : c ≤ v) (hc : 0 ≤ c) (hNm : ∀ s, ∀ b ∈ N, C.welfare lS s b ≤ m)
    (hRm : ∀ s, ∀ b ∈ R, b ∉ N → m ≤ C.welfare lS s b) : Regressive C lC lS m := by
  intro s b
  by_cases hbN : b ∈ N
  · have e := hN s b hbN
    exact ⟨fun h => by linarith, fun _ => hNm s b hbN⟩
  · by_cases hbR : b ∈ R
    · have e := hR s b hbR hbN
      exact ⟨fun _ => hRm s b hbR hbN, fun h => by linarith⟩
    · have e := hout s b hbN hbR
      exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem ward_stands {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being} (hb : ∀ s, ¬ compt s b)
    {φ : ℝ → ℝ} (hφ : Chooser φ) (h : ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l) :
    ¬ PrefersP C (judged C compt l l' b) (C.welfare l) := by
  have hj : judged C compt l l' b = C.welfare l' := by
    funext s c
    exact Freedom.judged_of_not_capable (hb s)
  rw [hj]
  intro hp
  obtain ⟨T, h1, h2⟩ := ((hp.apply φ hφ).and h).exists
  rw [value_eq_valueP, value_eq_valueP] at h2
  linarith

end InKind

section Contributions

noncomputable def laborSurplus (w x : ℝ) : ℝ := w * x - x ^ 2 / 2

theorem hours_best (w τe x : ℝ) :
    (1 - τe) * w * x - x ^ 2 / 2 ≤ (1 - τe) * w * ((1 - τe) * w) - ((1 - τe) * w) ^ 2 / 2 := by
  nlinarith [sq_nonneg (x - (1 - τe) * w)]

theorem excess_burden (w τe : ℝ) : laborSurplus w w - laborSurplus w ((1 - τe) * w) = (τe * w) ^ 2 / 2 := by
  unfold laborSurplus
  ring

theorem summers {w τ v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    laborSurplus w w - laborSurplus w ((1 - τ * (1 - v)) * w) ≤ laborSurplus w w - laborSurplus w ((1 - τ) * w) := by
  rw [excess_burden, excess_burden]
  have h : (τ * (1 - v) * w) ^ 2 = (1 - v) ^ 2 * (τ * w) ^ 2 := by ring
  have h2 : (1 - v) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (τ * w)]

theorem summers_strict {w τ v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) (hτw : τ * w ≠ 0) :
    laborSurplus w w - laborSurplus w ((1 - τ * (1 - v)) * w) < laborSurplus w w - laborSurplus w ((1 - τ) * w) := by
  rw [excess_burden, excess_burden]
  have h : (τ * (1 - v) * w) ^ 2 = (1 - v) ^ 2 * (τ * w) ^ 2 := by ring
  have h2 : (1 - v) ^ 2 < 1 := by nlinarith
  have h3 : 0 < (τ * w) ^ 2 := by positivity
  nlinarith

variable {W : World} {C : Contract W}

theorem unlinked_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lX lC : C.Law} {x0 w τ v : ℝ} (hS : Contract.SharesGain C G lX lC)
    (hX : Contract.Surplus C G k0 lX (x0 + laborSurplus w ((1 - τ) * w)))
    (hC : Contract.Surplus C G k0 lC (x0 + laborSurplus w ((1 - τ * (1 - v)) * w)))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lC s b)
    (hv0 : 0 < v) (hv1 : v ≤ 1) (hτw : τ * w ≠ 0) : ¬ C.Justified lX :=
  hS.not_justified_of_surplus hX hC hout (by linarith [summers_strict hv0 hv1 hτw])

theorem unlinked_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lC : C.Law}
    {x0 w τ v : ℝ} (hT : Transfers C G) (hlC : lC ∈ C.feasible)
    (hX : Contract.Surplus C G k0 lX (x0 + laborSurplus w ((1 - τ) * w)))
    (hC : Contract.Surplus C G k0 lC (x0 + laborSurplus w ((1 - τ * (1 - v)) * w)))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lC s b)
    (hv0 : 0 < v) (hv1 : v ≤ 1) (hτw : τ * w ≠ 0) : ¬ C.Justified lX :=
  unlinked_not_justified_of_sharesGain (hS := hT.sharesGain hlC (Contract.Surplus.toWaste hX hC hout (by
    linarith [summers_strict hv0 hv1 hτw])).le) hX hC hout hv0 hv1 hτw

end Contributions

section SafetyNet

theorem topUp_trap {e f k : ℝ} (he : e ≤ f) (hk : 0 < k) : max e f - k < max 0 f := by
  rw [max_eq_right he]
  have : f ≤ max 0 f := le_max_right _ _
  linarith

theorem nit_gain {e f ρ : ℝ} (hf : 0 ≤ f) (hph : ρ * e ≤ f) :
    (e + max (f - ρ * e) 0) - (0 + max (f - ρ * 0) 0) = (1 - ρ) * e := by
  rw [max_eq_left (by linarith), mul_zero, sub_zero, max_eq_left hf]
  ring

theorem nit_works_iff {e f ρ k : ℝ} (hf : 0 ≤ f) (hph : ρ * e ≤ f) :
    0 + max (f - ρ * 0) 0 < e + max (f - ρ * e) 0 - k ↔ k < (1 - ρ) * e := by
  have := nit_gain hf hph
  constructor <;> intro h <;> linarith

end SafetyNet

namespace Models

open Classical
open Worlds.Kinds (worldK mk mk_value mk_badMinority upto_univ)

inductive LU

  | none

  | full

  | part

noncomputable def wU1 : LU → Fin 3 → Fin 3 → ℝ
  | .none, s, b => if s = b then 3 else 9
  | .full, _, _ => 11 / 2
  | .part, s, b => if s = b then 11 / 2 else 31 / 4

noncomputable abbrev cU1 : Contract worldK := mk LU Set.univ wU1

theorem u1_results : cU1.Justified .part ∧ ¬ cU1.Justified .none ∧ ¬ cU1.Justified .full ∧ BadMinority cU1 := by
  have hpart : ∀ s b, (11 / 2 : ℝ) ≤ cU1.welfare .part s b := fun s b => by
    show (11 / 2 : ℝ) ≤ wU1 .part s b
    simp only [wU1]
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, fun hj => ?_, fun hj => ?_, mk_badMinority⟩
  · cases l' with
    | none => exact Contract.not_superior_of_floor hpart ⟨0, 0, by show wU1 .none 0 0 < 11 / 2; norm_num [wU1]⟩
    | full => exact Contract.not_superior_of_le fun s b => by show wU1 .full s b ≤ wU1 .part s b; exact hpart s b
    | part => exact Contract.superior_irrefl _
  · have h := insured_superior (C := cU1) (G := Finset.univ) (lN := .none) (lU := .part) (lo := 3) (hi := 9)
      (m := 11 / 2) (by norm_num) (by norm_num)
      (fun s b _ => by show wU1 .none s b = 3 ∨ wU1 .none s b = 9; simp only [wU1]; split_ifs <;> simp)
      (fun s b _ => ⟨hpart s b, by show wU1 .part s b ≤ 9; simp only [wU1]; split_ifs <;> norm_num⟩)
      (fun b _ => by
        show ∑ s : Fin 3, (1 : ℝ) * wU1 .none s b ≤ ∑ s : Fin 3, (1 : ℝ) * wU1 .part s b
        fin_cases b <;> norm_num [Fin.sum_univ_three, wU1])
      (fun _ b hb => absurd (Finset.mem_univ b) hb) (s₀ := 0) (Finset.mem_univ (0 : Fin 3))
      (by show wU1 .none 0 0 = 3; norm_num [wU1])
    exact hj.2 _ (Set.mem_univ _) h
  · exact Contract.not_justified_of_better (C := cU1) (l' := LU.part) (Set.mem_univ _)
      (fun s b => by show wU1 .full s b ≤ wU1 .part s b; exact hpart s b)
      ⟨1, 0, by show wU1 .full 1 0 < wU1 .part 1 0; norm_num [wU1]⟩ hj

theorem u1_mean_needed : ¬ cU1.Superior .full .none :=
  Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
    rw [mk_value, mk_value]
    norm_num [Fin.sum_univ_three, wU1])

noncomputable def wU2 : LU → Fin 3 → Fin 3 → ℝ
  | .none, s, b => if s = b then 3 else 9
  | .full, _, _ => 13 / 2
  | .part, s, b => if s = b then 11 / 2 else 31 / 4

noncomputable abbrev cU2 : Contract worldK := mk LU Set.univ wU2

theorem u2_results : cU2.Justified .full ∧ cU2.Justified .part ∧ ¬ cU2.Justified .none ∧ BadMinority cU2 := by
  have hpart : ∀ s b, (11 / 2 : ℝ) ≤ cU2.welfare .part s b := fun s b => by
    show (11 / 2 : ℝ) ≤ wU2 .part s b
    simp only [wU2]
    split_ifs <;> norm_num
  have hfull : ∀ s b, (13 / 2 : ℝ) ≤ cU2.welfare .full s b := fun _ _ => le_rfl
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun hj => ?_, mk_badMinority⟩
  · cases l' with
    | none => exact Contract.not_superior_of_floor hfull ⟨0, 0, by show wU2 .none 0 0 < 13 / 2; norm_num [wU2]⟩
    | full => exact Contract.superior_irrefl _
    | part => exact Contract.not_superior_of_floor hfull ⟨0, 0, by show wU2 .part 0 0 < 13 / 2; norm_num [wU2]⟩
  · cases l' with
    | none => exact Contract.not_superior_of_floor hpart ⟨0, 0, by show wU2 .none 0 0 < 11 / 2; norm_num [wU2]⟩
    | full =>
      exact Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
        rw [mk_value, mk_value]
        norm_num [Fin.sum_univ_three, wU2])
    | part => exact Contract.superior_irrefl _
  · have h := insured_superior (C := cU2) (G := Finset.univ) (lN := .none) (lU := .part) (lo := 3) (hi := 9)
      (m := 11 / 2) (by norm_num) (by norm_num)
      (fun s b _ => by show wU2 .none s b = 3 ∨ wU2 .none s b = 9; simp only [wU2]; split_ifs <;> simp)
      (fun s b _ => ⟨hpart s b, by show wU2 .part s b ≤ 9; simp only [wU2]; split_ifs <;> norm_num⟩)
      (fun b _ => by
        show ∑ s : Fin 3, (1 : ℝ) * wU2 .none s b ≤ ∑ s : Fin 3, (1 : ℝ) * wU2 .part s b
        fin_cases b <;> norm_num [Fin.sum_univ_three, wU2])
      (fun _ b hb => absurd (Finset.mem_univ b) hb) (s₀ := 0) (Finset.mem_univ (0 : Fin 3))
      (by show wU2 .none 0 0 = 3; norm_num [wU2])
    exact hj.2 _ (Set.mem_univ _) h

inductive LR

  | none

  | mutualPool

  | spread

noncomputable def wR : LR → Fin 3 → Fin 3 → ℝ
  | .none, s, b => if b = 0 then 8 else if s = 0 then 2 else 8
  | .mutualPool, s, b => if b = 0 then 8 else if s = 0 then 2 else 8
  | .spread, s, _ => if s = 0 then 4 else 8

noncomputable abbrev cR : Contract worldK := mk LR Set.univ wR

theorem r_results : (¬ cR.Superior .mutualPool .none ∧ ¬ cR.Superior .none .mutualPool) ∧ cR.Superior .spread .none ∧
    cR.Justified .spread ∧ ¬ cR.Justified .none ∧ ¬ cR.Justified .mutualPool ∧ BadMinority cR := by
  have hG : ({1, 2} : Finset (Fin 3)).Nonempty := ⟨1, by simp⟩
  have hcommon : ∀ s, ∀ b ∈ ({1, 2} : Finset (Fin 3)), cR.welfare .none s b = if s = 0 then 2 else 8 := by
    intro s b hb
    show wR .none s b = _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [wR]
  have hmean_all : ∀ s, MarketFailures.mean cR Finset.univ .none s = if s = 0 then 4 else 8 := by
    intro s
    show (∑ b : Fin 3, (1 : ℝ) * wR .none s b) / ∑ _b : Fin 3, (1 : ℝ) = _
    fin_cases s <;> norm_num [Fin.sum_univ_three, wR]
    decide
  have hpool := pool_useless (C := cR) (l := LR.none) (lM := LR.mutualPool) hG hcommon
    (fun s b hb => by
      rw [mean_of_common hG hcommon s]
      show wR .mutualPool s b = _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp [wR])
    (fun s b hb => by
      show wR .mutualPool s b = wR .none s b
      simp [wR])
  have hpub : cR.Superior .spread .none := MarketFailures.equalize_superior (G := Finset.univ)
    (fun s b _ => by rw [hmean_all s]; show wR .spread s b = _; simp [wR])
    (fun _ b hb => absurd (Finset.mem_univ b) hb)
    ⟨0, 1, Finset.mem_univ _, by rw [hmean_all 0]; show wR .none 0 1 ≠ _; norm_num [wR]⟩
  have hfl : ∀ s b, (4 : ℝ) ≤ cR.welfare .spread s b := fun s b => by
    show (4 : ℝ) ≤ wR .spread s b
    simp only [wR]
    split_ifs <;> norm_num
  refine ⟨⟨hpool.2.1, hpool.2.2⟩, hpub, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun hj => hj.2 _ (Set.mem_univ _) hpub,
    fun hj => hj.2 LR.spread (Set.mem_univ _) ?_, mk_badMinority⟩
  · cases l' with
    | none => exact Contract.not_superior_of_floor hfl ⟨0, 1, by show wR .none 0 1 < 4; norm_num [wR]⟩
    | mutualPool => exact Contract.not_superior_of_floor hfl ⟨0, 1, by show wR .mutualPool 0 1 < 4; norm_num [wR]⟩
    | spread => exact Contract.superior_irrefl _
  · exact Contract.superior_of_superior_of_prefers hpub
      (Contract.prefers_of_le fun s b => (hpool.1 s b).ge)

inductive LS

  | mand

  | free

noncomputable def wS : LS → Fin 3 → Fin 3 → ℝ
  | .mand, _, b => if b = 1 then 7 else 8
  | .free, s, b => if b = 1 then (if s = 1 then 7 else 9) else (if s = 1 then 5 else 8)

noncomputable abbrev cS : Contract worldK := mk LS Set.univ wS

theorem s_results : cS.Superior .mand .free ∧ cS.Justified .mand ∧ ¬ cS.Justified .free ∧
    (∀ u : ℝ → ℝ, Monotone u → u (9 - 1 / 3 * 6) ≤ (1 - 1 / 3) * u 9 + 1 / 3 * u (max (9 - 6) 7)) ∧
    (∀ compt : cS.State → worldK.Being → Prop,
      ¬ cS.PrefersP (cS.judged compt .mand .free 1) (cS.welfare .mand)) ∧ BadMinority cS := by
  have hsup : cS.Superior .mand .free := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [mk_value, mk_value]
      simp only [Fin.sum_univ_three, wS]
      norm_num
      have := Contract.spread_le hφ (a := 8) (b := 7) (a' := 5) (b' := 9) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · rw [mk_value, mk_value]
      norm_num [Fin.sum_univ_three, wS]
  have hfl : ∀ s b, (7 : ℝ) ≤ cS.welfare .mand s b := fun s b => by
    show (7 : ℝ) ≤ wS .mand s b
    simp only [wS]
    split_ifs <;> norm_num
  refine ⟨hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun hj => hj.2 _ (Set.mem_univ _) hsup,
    fun u hu => samaritan_no_insurance hu (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fun compt => samaritan_stands (Filter.Eventually.of_forall fun T => ?_), mk_badMinority⟩
  · cases l' with
    | mand => exact Contract.superior_irrefl _
    | free => exact Contract.not_superior_of_floor hfl ⟨1, 0, by show wS .free 1 0 < 7; norm_num [wS]⟩
  · rw [value_eq_valueP]
    simp only [Contract.valueP, upto_univ]
    simp only [Contract.judged]
    show ∑ s : Fin 3, ∑ b : Fin 3, (1 : ℝ) * 1 * id (if b = 1 ∧ compt s 1 then max (wS .free s b) (wS .mand s b)
        else wS .free s b) < ∑ s : Fin 3, ∑ b : Fin 3, (1 : ℝ) * 1 * id (wS .mand s b)
    have hle : ∀ s b, (if b = 1 ∧ compt s 1 then max (wS .free s b) (wS .mand s b) else wS .free s b) =
        wS .free s b := by
      intro s b
      split_ifs with h
      · rw [max_eq_left]
        rw [h.1]
        fin_cases s <;> norm_num [wS]
      · rfl
    simp only [hle, id]
    norm_num [Fin.sum_univ_three, wS]

inductive LK

  | cash

  | screen

noncomputable def wK (v : ℝ) : LK → Fin 3 → Fin 3 → ℝ
  | .cash, _, b => if b = 0 then 3 else 9
  | .screen, _, b => if b = 0 then 2 + v else 8

noncomputable abbrev cK (v : ℝ) : Contract worldK := mk LK Set.univ (wK v)

theorem k_regressive {v : ℝ} (hv : 1 ≤ v) (hv8 : 2 + v ≤ 8) : Regressive (cK v) .cash .screen (2 + v) :=
  screen_regressive (N := {0}) (R := {1, 2}) (v := v) (c := 1)
    (fun s b hb => by rw [Finset.mem_singleton] at hb; subst hb; show wK v .screen s 0 = wK v .cash s 0 + (v - 1)
                      simp [wK]; ring)
    (fun s b hb hbN => by
      show wK v .screen s b = wK v .cash s b - 1
      have : b ≠ 0 := fun h => hbN (by rw [h]; exact Finset.mem_singleton_self 0)
      simp [wK, this]; norm_num)
    (fun s b hbN hbR => by
      exfalso
      fin_cases b <;> simp_all)
    hv (by norm_num)
    (fun s b hb => by rw [Finset.mem_singleton] at hb; subst hb; show wK v .screen s 0 ≤ 2 + v; simp [wK])
    (fun s b hb hbN => by
      show 2 + v ≤ wK v .screen s b
      have : b ≠ 0 := fun h => hbN (by rw [h]; exact Finset.mem_singleton_self 0)
      simp [wK, this]; linarith)

theorem k1_results : (cK 2).Justified .cash ∧ (cK 2).Justified .screen ∧ BadMinority (cK 2) := by
  have hfl : ∀ s b, (4 : ℝ) ≤ (cK 2).welfare .screen s b := fun s b => by
    show (4 : ℝ) ≤ wK 2 .screen s b
    simp only [wK]
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  · cases l' with
    | cash => exact Contract.superior_irrefl _
    | screen =>
      exact Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
        rw [mk_value, mk_value]
        norm_num [Fin.sum_univ_three, wK])
  · cases l' with
    | cash => exact Contract.not_superior_of_floor hfl ⟨0, 0, by show wK 2 .cash 0 0 < 4; norm_num [wK]⟩
    | screen => exact Contract.superior_irrefl _

theorem k2_results : ¬ (cK (3 / 4)).Justified .screen ∧ (cK (3 / 4)).Justified .cash ∧ BadMinority (cK (3 / 4)) := by
  have hrej : ¬ (cK (3 / 4)).Justified .screen :=
    screen_not_justified (C := cK (3 / 4)) (lC := LK.cash) (lS := LK.screen) (N := {0}) (R := {1, 2}) (c := 1)
      (v := 3 / 4)
      (fun s b hb => by
        rw [Finset.mem_singleton] at hb; subst hb
        show wK (3 / 4) .screen s 0 = wK (3 / 4) .cash s 0 + (3 / 4 - 1)
        norm_num [wK])
      (fun s b hb hbN => by
        show wK (3 / 4) .screen s b = wK (3 / 4) .cash s b - 1
        have : b ≠ 0 := fun h => hbN (by rw [h]; exact Finset.mem_singleton_self 0)
        simp [wK, this]; norm_num)
      (fun s b hbN hbR => by exfalso; fin_cases b <;> simp_all)
      (by norm_num) (by norm_num) (Finset.mem_singleton_self 0) 0 (Set.mem_univ _)
  refine ⟨hrej, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  cases l' with
  | cash => exact Contract.superior_irrefl _
  | screen =>
    exact Contract.not_superior_of_le fun s b => by
      show wK (3 / 4) .screen s b ≤ wK (3 / 4) .cash s b
      simp only [wK]
      split_ifs <;> norm_num

theorem k3_results : (cK 3).Superior .screen .cash ∧ ¬ (cK 3).Justified .cash ∧ BadMinority (cK 3) := by
  have hR := k_regressive (v := 3) (by norm_num) (by norm_num)
  have hloss : ∃ s b, (cK 3).welfare .cash s b < (cK 3).welfare .screen s b :=
    ⟨0, 0, by show wK 3 .cash 0 0 < wK 3 .screen 0 0; norm_num [wK]⟩
  have hsup : (cK 3).Superior .screen .cash := (screen_verdict hR hloss).1.2
    (Filter.Eventually.of_forall fun T => by
      simp only [Contract.netGain, upto_univ]
      show ∑ s : Fin 3, ∑ b : Fin 3, (1 : ℝ) * 1 * (wK 3 .cash s b - wK 3 .screen s b) ≤ 0
      norm_num [Fin.sum_univ_three, wK])
  exact ⟨hsup, fun hj => hj.2 _ (Set.mem_univ _) hsup, mk_badMinority⟩

inductive LA

  | ban

  | adopt

  | tax

noncomputable def wA : LA → Fin 3 → Fin 3 → ℝ
  | .ban, _, _ => 5
  | .adopt, _, b => if b = 0 then 9 else if b = 1 then 3 else 6
  | .tax, _, b => if b = 0 then 8 else if b = 1 then 4 else 11 / 2

noncomputable abbrev cA : Contract worldK := Worlds.Kinds.mkT LA Set.univ wA

instance : Nonempty cA.State := ⟨(0 : Fin 3)⟩

theorem cA_surplus (l : LA) (τ : Worlds.Kinds.Tr) (hτ : ∀ s, ∑ b, τ s b = 0) :
    Contract.Surplus cA Finset.univ (fun _ => 0) (l, τ) (∑ b, wA l 0 b) := by
  intro s
  show ∑ b ∈ Finset.univ, (wA l s b + τ s b) = 0 + ∑ b, wA l 0 b
  rw [Finset.sum_add_distrib, hτ s]
  cases l <;> norm_num [wA, Fin.sum_univ_three]

noncomputable def eqA : Worlds.Kinds.Tr := fun s b => 6 - wA .adopt s b

theorem a_results :
    (∀ τ : Worlds.Kinds.Tr, (∀ s, ∑ b, τ s b = 0) → ¬ cA.Justified (LA.ban, τ)) ∧
    (∀ τ : Worlds.Kinds.Tr, (∀ s, ∑ b, τ s b = 0) → ¬ cA.Justified (LA.tax, τ)) ∧
    ¬ cA.Justified (LA.adopt, 0) ∧ cA.Justified (LA.adopt, eqA) ∧ BadMinority cA := by
  have hadopt : ((LA.adopt, (0 : Worlds.Kinds.Tr)) : cA.Law) ∈ cA.feasible :=
    ⟨Set.mem_univ _, fun s => by simp⟩
  have hsure : ∀ s b, cA.welfare (LA.adopt, eqA) s b = 6 := fun s b => by
    show wA .adopt s b + (6 - wA .adopt s b) = 6
    ring
  have heqf : ((LA.adopt, eqA) : cA.Law) ∈ cA.feasible := ⟨Set.mem_univ _, fun s => by
    show ∑ b, (6 - wA .adopt s b) = 0
    norm_num [wA, Fin.sum_univ_three]⟩
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun hj => ?_, ?_, Worlds.Kinds.mkF_badMinority⟩
  · refine Contract.Transfers.not_justified_of_surplus Worlds.Kinds.mkT_transfers hadopt
      (cA_surplus .ban τ hτ) (cA_surplus .adopt 0 (fun s => by simp)) (fun s b hb => absurd (Finset.mem_univ b) hb) ?_
    norm_num [wA, Fin.sum_univ_three]
  · have hX : (∑ b, wA .tax 0 b) = 16 + techSurplus 2 (2 - 1) := by
      norm_num [wA, Fin.sum_univ_three, techSurplus]
    have hG : (∑ b, wA .adopt 0 b) = 16 + techSurplus 2 2 := by
      norm_num [wA, Fin.sum_univ_three, techSurplus]
    have sX := cA_surplus .tax τ hτ
    have sG := cA_surplus .adopt 0 (fun s => by simp)
    rw [hX] at sX
    rw [hG] at sG
    exact useTax_not_justified Worlds.Kinds.mkT_transfers hadopt sX sG
      (fun s b hb => absurd (Finset.mem_univ b) hb) one_ne_zero
  · refine hj.2 (LA.adopt, eqA) heqf (Contract.superior_of_equalize (G := Finset.univ) (w0 := 1) (m := fun _ => 6)
      (fun _ _ => rfl) (fun s b _ => hsure s b) (fun s => ?_) (fun _ b hb => absurd (Finset.mem_univ b) hb)
      ⟨0, 1, Finset.mem_univ _, ?_⟩)
    · show ∑ b ∈ Finset.univ, (wA .adopt s b + 0) ≤ (Finset.univ : Finset (Fin 3)).card * 6
      norm_num [wA, Fin.sum_univ_three]
    · show wA .adopt 0 1 + 0 < 6
      norm_num [wA]
  · refine Contract.justified_of_equal heqf hsure ?_
    rintro ⟨l, τ⟩ ⟨-, hτ⟩ hge s b
    refine le_antisymm ?_ (hge s b)
    have hsum : cA.welfare (l, τ) s 0 + cA.welfare (l, τ) s 1 + cA.welfare (l, τ) s 2 ≤ 3 * 6 := by
      have h := hτ s
      simp only [Fin.sum_univ_three] at h
      show (wA l s 0 + τ s 0) + (wA l s 1 + τ s 1) + (wA l s 2 + τ s 2) ≤ 3 * 6
      cases l <;> norm_num [wA] <;> linarith
    exact Employment.Models.le_of_three (f := fun b => cA.welfare (l, τ) s b) (hge s) hsum b

inductive LD

  | mandate

  | optOut

  | optIn

  | none

noncomputable def wD : LD → Fin 3 → Fin 3 → ℝ
  | .mandate, _, b => if b = 0 then 7 else if b = 1 then 2 else 11 / 2
  | .optOut, _, b => if b = 0 then 7 else if b = 1 then 4 else 11 / 2
  | .optIn, _, b => if b = 0 then 6 else 5
  | .none, _, _ => 5

noncomputable abbrev cD : Contract worldK := mk LD Set.univ wD

theorem d_results : ¬ cD.Justified .mandate ∧ ¬ cD.Justified .none ∧ cD.Justified .optOut ∧ cD.Justified .optIn ∧
    BadMinority cD := by
  have hOI : ∀ s b, cD.welfare .optIn s b ≥ 5 := fun s b => by
    show (5 : ℝ) ≤ wD .optIn s b
    simp only [wD]
    split_ifs <;> norm_num
  refine ⟨fun hj => ?_, fun hj => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mk_badMinority⟩
  · refine Contract.not_justified_of_better (C := cD) (l' := LD.optOut) (Set.mem_univ _) (fun s b => ?_)
      ⟨0, 1, by show wD .mandate 0 1 < wD .optOut 0 1; norm_num [wD]⟩ hj
    show wD .mandate s b ≤ wD .optOut s b
    simp only [wD]
    split_ifs <;> norm_num
  · refine Contract.not_justified_of_better (C := cD) (l' := LD.optIn) (Set.mem_univ _)
      (fun s b => by show (5 : ℝ) ≤ wD .optIn s b; exact hOI s b)
      ⟨0, 0, by show wD .none 0 0 < wD .optIn 0 0; norm_num [wD]⟩ hj
  · have hu : ∀ l : LD, l ≠ .optOut → ¬ cD.Superior l .optOut := by
      intro l hl
      refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
      rw [mk_value, mk_value]
      cases l <;> first | exact absurd rfl hl | norm_num [Fin.sum_univ_three, wD]
    by_cases hl : l' = .optOut
    · subst hl; exact Contract.superior_irrefl _
    · exact hu l' hl
  · cases l' with
    | optIn => exact Contract.superior_irrefl _
    | mandate =>
      exact Contract.not_superior_of_floor (t := 5) (fun s b => hOI s b)
        ⟨0, 1, by show wD .mandate 0 1 < 5; norm_num [wD]⟩
    | optOut =>
      exact Contract.not_superior_of_floor (t := 5) (fun s b => hOI s b)
        ⟨0, 1, by show wD .optOut 0 1 < 5; norm_num [wD]⟩
    | none =>
      exact Contract.not_superior_of_le fun s b => by show (5 : ℝ) ≤ wD .optIn s b; exact hOI s b

inductive LW

  | kind

  | cash

noncomputable def wW : LW → Fin 3 → Fin 3 → ℝ
  | .kind, _, b => if b = 2 then 6 else 8
  | .cash, s, b => if b = 2 then (if s = 0 then 2 else 7) else 8

noncomputable abbrev cW : Contract worldK := mk LW Set.univ wW

theorem w_results : ((1 - 1 / 3 : ℝ) * 7 + 1 / 3 * ((1 - 5 / 7) * 7) < 6 / 7 * 7) ∧ cW.Superior .kind .cash ∧
    ¬ cW.Justified .cash ∧
    (∀ compt : cW.State → worldK.Being → Prop, (∀ s, ¬ compt s 2) →
      ¬ cW.PrefersP (cW.judged compt .kind .cash 2) (cW.welfare .kind)) ∧ BadMinority cW := by
  have hv : ∀ T, cW.value T id .cash < cW.value T id .kind := fun T => by
    rw [mk_value, mk_value]
    norm_num [Fin.sum_univ_three, wW]
  have hsup : cW.Superior .kind .cash := by
    refine Contract.superior_of_expect (fun φ hφ b => ?_) ⟨2, ?_⟩
    · by_cases hb : b = 2
      · subst hb
        refine Contract.expect_le_of_floor (x := 6) (fun s => ?_) ?_ hφ
        · show (6 : ℝ) ≤ wW .kind s 2
          norm_num [wW]
        · show ∑ s : Fin 3, (1 : ℝ) * wW .cash s 2 ≤ (∑ _s : Fin 3, (1 : ℝ)) * 6
          norm_num [Fin.sum_univ_three, wW]
      · unfold Contract.expect
        refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
        show (1 : ℝ) * φ (wW .cash s b) = 1 * φ (wW .kind s b)
        simp [wW, hb]
    · show ∑ s : Fin 3, (1 : ℝ) * id (wW .cash s 2) < ∑ s : Fin 3, (1 : ℝ) * id (wW .kind s 2)
      norm_num [Fin.sum_univ_three, wW]
  exact ⟨by norm_num, hsup, fun hj => hj.2 _ (Set.mem_univ _) hsup,
    fun compt hc => ward_stands hc chooser_id (Filter.Eventually.of_forall hv), mk_badMinority⟩

end Models

namespace GenModels

open Worlds.Gens

inductive LP

  | funded

  | payg

noncomputable def wP1 : LP → Fin 3 → ℕ × Fin 3 → ℝ
  | .funded, _, _ => 10
  | .payg, _, b => if b.1 = 0 then 11 else 21 / 2

noncomputable abbrev cP1 : Contract worldG := mkG LP Set.univ wP1

theorem p1_results : ¬ cP1.Justified .funded ∧ cP1.Justified .payg ∧ BadMinority cP1 := by
  have hle : ∀ s b, cP1.welfare .funded s b ≤ cP1.welfare .payg s b := fun s b => by
    show wP1 .funded s b ≤ wP1 .payg s b
    simp only [wP1]
    split_ifs <;> norm_num
  refine ⟨fun hj => Contract.not_justified_of_better (C := cP1) (l' := LP.payg) (Set.mem_univ _) hle
      ⟨0, (0, 0), by show wP1 .funded 0 (0, 0) < wP1 .payg 0 (0, 0); norm_num [wP1]⟩ hj,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkG_badMinority⟩
  cases l' with
  | funded => exact Contract.not_superior_of_le hle
  | payg => exact Contract.superior_irrefl _

noncomputable def wP2 : LP → Fin 3 → ℕ × Fin 3 → ℝ
  | .funded, _, _ => 10
  | .payg, _, b => if b.1 = 0 then 11 else 19 / 2

noncomputable abbrev cP2 : Contract worldG := mkG LP Set.univ wP2

theorem p2_results : ¬ cP2.Justified .payg ∧ cP2.Justified .funded ∧ BadMinority cP2 := by
  have hrest : ∀ s b, b ∉ firstGen → cP2.welfare .payg s b ≤ cP2.welfare .funded s b := fun s b hb => by
    show wP2 .payg s b ≤ wP2 .funded s b
    have : b.1 ≠ 0 := fun h => hb (mem_firstGen.2 h)
    simp only [wP2, this, ite_false]
    norm_num
  have hloss : ∀ n, (3 / 2 : ℝ) ≤ ∑ s ∈ cP2.states, cP2.prob s * cP2.chance (later n) *
      (cP2.welfare .funded s (later n) - cP2.welfare .payg s (later n)) := fun n => by
    show (3 / 2 : ℝ) ≤ ∑ s : Fin 3, (1 : ℝ) * 1 * (wP2 .funded s (later n) - wP2 .payg s (later n))
    simp [wP2, later]
    norm_num
  have hgen : ∀ n, worldG.gen (later n) ≤ n + 1 := fun n => le_rfl
  refine ⟨payg_not_justified (G0 := firstGen) (m := 10) (by norm_num) (Set.mem_univ LP.funded)
      (fun s b => ⟨fun _ => le_rfl, fun _ => le_rfl⟩) hrest later later_injective later_not_first hgen hloss,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkG_badMinority⟩
  cases l' with
  | funded => exact Contract.superior_irrefl _
  | payg => exact payg_not_superior (by norm_num) hrest later later_injective later_not_first hgen hloss

noncomputable def wP3 : LP → Fin 3 → ℕ × Fin 3 → ℝ
  | .funded, _, b => if b.1 = 0 then 6 else 10
  | .payg, _, b => if b.1 = 0 then 7 else 19 / 2

noncomputable abbrev cP3 : Contract worldG := mkG LP Set.univ wP3

theorem p3_results : cP3.Justified .payg ∧ cP3.Justified .funded ∧ BadMinority cP3 := by
  have hrest : ∀ s b, b ∉ firstGen → cP3.welfare .payg s b ≤ cP3.welfare .funded s b := fun s b hb => by
    show wP3 .payg s b ≤ wP3 .funded s b
    have : b.1 ≠ 0 := fun h => hb (mem_firstGen.2 h)
    simp only [wP3, this, ite_false]
    norm_num
  have hloss : ∀ n, (3 / 2 : ℝ) ≤ ∑ s ∈ cP3.states, cP3.prob s * cP3.chance (later n) *
      (cP3.welfare .funded s (later n) - cP3.welfare .payg s (later n)) := fun n => by
    show (3 / 2 : ℝ) ≤ ∑ s : Fin 3, (1 : ℝ) * 1 * (wP3 .funded s (later n) - wP3 .payg s (later n))
    simp [wP3, later]
    norm_num
  have hfl : ∀ s b, (7 : ℝ) ≤ cP3.welfare .payg s b := fun s b => by
    show (7 : ℝ) ≤ wP3 .payg s b
    simp only [wP3]
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkG_badMinority⟩
  · cases l' with
    | funded =>
      exact Contract.not_superior_of_floor hfl ⟨0, (0, 0), by show wP3 .funded 0 (0, 0) < 7; norm_num [wP3]⟩
    | payg => exact Contract.superior_irrefl _
  · cases l' with
    | funded => exact Contract.superior_irrefl _
    | payg => exact payg_not_superior (by norm_num) hrest later later_injective later_not_first (fun n => le_rfl) hloss

inductive LB

  | keep

  | abolish

  | compensated
  deriving DecidableEq

noncomputable def wP4 : LB → Fin 3 → ℕ × Fin 3 → ℝ
  | .keep, _, _ => 10
  | .abolish, _, b => if b.1 = 0 then 9 else 21 / 2
  | .compensated, _, _ => 10

noncomputable abbrev cP4 : Contract worldG := mkG LB Set.univ wP4

theorem p4_results : (∀ s b, cP4.welfare .compensated s b = cP4.welfare .keep s b) ∧
    Regressive cP4 .abolish .keep 10 ∧ cP4.Justified .keep ∧ cP4.Justified .compensated ∧
    cP4.Justified .abolish ∧ BadMinority cP4 := by
  have hrest : ∀ (l : LB), l ≠ .abolish → ∀ s b, b ∉ firstGen → cP4.welfare l s b ≤ cP4.welfare .abolish s b := by
    intro l hl s b hb
    have : b.1 ≠ 0 := fun h => hb (mem_firstGen.2 h)
    cases l
    · show wP4 .keep s b ≤ wP4 .abolish s b
      simp only [wP4, this, ite_false]
      norm_num
    · exact absurd rfl hl
    · show wP4 .compensated s b ≤ wP4 .abolish s b
      simp only [wP4, this, ite_false]
      norm_num
  have hloss : ∀ (l : LB), l ≠ .abolish → ∀ n, (3 / 2 : ℝ) ≤ ∑ s ∈ cP4.states, cP4.prob s *
      cP4.chance (later n) * (cP4.welfare .abolish s (later n) - cP4.welfare l s (later n)) := by
    intro l hl n
    cases l
    · show (3 / 2 : ℝ) ≤ ∑ s : Fin 3, (1 : ℝ) * 1 * (wP4 .abolish s (later n) - wP4 .keep s (later n))
      simp [wP4, later]
      norm_num
    · exact absurd rfl hl
    · show (3 / 2 : ℝ) ≤ ∑ s : Fin 3, (1 : ℝ) * 1 * (wP4 .abolish s (later n) - wP4 .compensated s (later n))
      simp [wP4, later]
      norm_num
  have heq : ∀ s b, cP4.welfare .compensated s b = cP4.welfare .keep s b := fun _ _ => rfl
  have hfl : ∀ s b, (10 : ℝ) ≤ cP4.welfare .keep s b := fun _ _ => le_rfl
  have hkeep : cP4.Justified .keep := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l' with
    | keep => exact Contract.superior_irrefl _
    | abolish =>
      exact Contract.not_superior_of_floor hfl ⟨0, (0, 0), by show wP4 .abolish 0 (0, 0) < 10; norm_num [wP4]⟩
    | compensated => exact Contract.not_superior_of_le fun s b => (heq s b).le
  refine ⟨heq, fun s b => ⟨fun _ => le_rfl, fun _ => le_rfl⟩, hkeep,
    Contract.justified_congr hkeep (Set.mem_univ _) heq, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkG_badMinority⟩
  cases l' with
  | keep =>
    exact payg_not_superior (by norm_num) (hrest .keep (by decide)) later later_injective later_not_first
      (fun n => le_rfl) (hloss .keep (by decide))
  | abolish => exact Contract.superior_irrefl _
  | compensated =>
    exact payg_not_superior (by norm_num) (hrest .compensated (by decide)) later later_injective later_not_first
      (fun n => le_rfl) (hloss .compensated (by decide))

@[deprecated (since := "2026-12-11")] alias kindG := Worlds.Gens.kindG
@[deprecated (since := "2026-12-11")] alias substrateG := Worlds.Gens.substrateG
@[deprecated (since := "2026-12-11")] alias kindG_ne_animal := Worlds.Gens.kindG_ne_animal
@[deprecated (since := "2026-12-11")] alias site := Worlds.Gens.site
@[deprecated (since := "2026-12-11")] alias host := Worlds.Gens.host
@[deprecated (since := "2026-12-11")] alias host_site := Worlds.Gens.host_site
@[deprecated (since := "2026-12-11")] alias worldG := Worlds.Gens.worldG
@[deprecated (since := "2026-12-11")] alias totG := Worlds.Gens.totG
@[deprecated (since := "2026-12-11")] alias envO := Worlds.Gens.envO
@[deprecated (since := "2026-12-11")] alias useO := Worlds.Gens.useO
@[deprecated (since := "2026-12-11")] alias envO_step := Worlds.Gens.envO_step
@[deprecated (since := "2026-12-11")] alias envO_nonneg := Worlds.Gens.envO_nonneg
@[deprecated (since := "2026-12-11")] alias useO_nonneg := Worlds.Gens.useO_nonneg
@[deprecated (since := "2026-12-11")] alias totG_nonneg := Worlds.Gens.totG_nonneg
@[deprecated (since := "2026-12-11")] alias mkG := Worlds.Gens.mkG
@[deprecated (since := "2026-12-11")] alias mkG_badMinority := Worlds.Gens.mkG_badMinority
@[deprecated (since := "2026-12-11")] alias firstGen := Worlds.Gens.firstGen
@[deprecated (since := "2026-12-11")] alias mem_firstGen := Worlds.Gens.mem_firstGen
@[deprecated (since := "2026-12-11")] alias later := Worlds.Gens.later
@[deprecated (since := "2026-12-11")] alias later_injective := Worlds.Gens.later_injective
@[deprecated (since := "2026-12-11")] alias later_not_first := Worlds.Gens.later_not_first

end GenModels

@[deprecated (since := "2026-12-11")] alias not_prefersP_of_util := Contract.not_prefersP_of_util
@[deprecated (since := "2026-12-11")] alias exAnteFreedomStrict_of_weighed := Contract.exAnteFreedomStrict_of_weighed
@[deprecated (since := "2026-12-11")] alias netGain_eventually_neg := Contract.netGain_eventually_neg
@[deprecated (since := "2026-12-11")] alias exists_loss := Contract.exists_loss
@[deprecated (since := "2026-12-11")] alias screen_verdict := Contract.screen_verdict
@[deprecated (since := "2026-12-11")] alias mean_of_common := MarketFailures.mean_of_common
@[deprecated (since := "2026-12-11")] alias pool_useless := MarketFailures.pool_useless

end Lex.SocialInsurance
