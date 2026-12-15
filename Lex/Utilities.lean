import Lex.Antitrust
import Lex.SharesGain

open Finset

namespace Lex.Utilities

open Contract

section RateOfReturn

variable {τ : Type*}

def rorProfit (s r : ℝ) (O K : τ → ℝ) (t : τ) : ℝ := (O t + s * K t) - O t - r * K t

def capProfit (R r : ℝ) (O K : τ → ℝ) (t : τ) : ℝ := R - (O t + r * K t)

theorem rorProfit_eq (s r : ℝ) (O K : τ → ℝ) (t : τ) : rorProfit s r O K t = (s - r) * K t := by
  unfold rorProfit; ring

theorem aj_bias {s r : ℝ} {O K : τ → ℝ} {t₁ t₂ : τ} (hsr : r < s) (hK : K t₁ < K t₂) :
    rorProfit s r O K t₁ < rorProfit s r O K t₂ := by
  rw [rorProfit_eq, rorProfit_eq]
  exact mul_lt_mul_of_pos_left hK (by linarith)

theorem aj_choice {s r : ℝ} {O K : τ → ℝ} {T : Set τ} {ts : τ} (hsr : r < s)
    (hmax : ∀ t ∈ T, rorProfit s r O K t ≤ rorProfit s r O K ts) : ∀ t ∈ T, K t ≤ K ts := by
  intro t ht
  by_contra h
  exact absurd (hmax t ht) (not_le.2 (aj_bias hsr (lt_of_not_ge h)))

theorem aj_inefficient {s r : ℝ} {O K : τ → ℝ} {T : Set τ} {t₁ t₂ : τ} (hsr : r < s) (h₂ : t₂ ∈ T)
    (hK : K t₁ < K t₂) : ¬ ∀ t ∈ T, rorProfit s r O K t ≤ rorProfit s r O K t₁ :=
  fun hmax => absurd (hmax t₂ h₂) (not_le.2 (aj_bias hsr hK))

theorem ror_passes_costs {s r : ℝ} {O K : τ → ℝ} {t₁ t₂ : τ} (hK : K t₁ = K t₂) :
    rorProfit s r O K t₁ = rorProfit s r O K t₂ := by
  rw [rorProfit_eq, rorProfit_eq, hK]

theorem aj_needed {r : ℝ} {O K : τ → ℝ} :
    (∀ t, rorProfit r r O K t = 0) ∧
      ∀ {s : ℝ} {t₁ t₂ : τ}, s < r → K t₁ < K t₂ → rorProfit s r O K t₂ < rorProfit s r O K t₁ := by
  refine ⟨fun t => by rw [rorProfit_eq]; ring, fun {s t₁ t₂} hs hK => ?_⟩
  rw [rorProfit_eq, rorProfit_eq]
  nlinarith

theorem cap_minimizes_cost {R r : ℝ} {O K : τ → ℝ} {T : Set τ} {ts : τ} :
    (∀ t ∈ T, capProfit R r O K t ≤ capProfit R r O K ts) ↔ ∀ t ∈ T, O ts + r * K ts ≤ O t + r * K t := by
  unfold capProfit
  constructor <;> intro h t ht <;> have := h t ht <;> linarith

theorem cap_keeps_saving (R c Δ : ℝ) : (R - (c - Δ)) - (R - c) = Δ := by ring

def Invests (σ Δ T k : ℝ) : Prop := k ≤ σ * Δ * T

theorem invests_iff {σ Δ T k : ℝ} : Invests σ Δ T k ↔ k ≤ σ * Δ * T := Iff.rfl

theorem invests_mono {σ σ' Δ T T' k : ℝ} (hσ : 0 ≤ σ) (hΔ : 0 ≤ Δ) (hT0 : 0 ≤ T) (hσσ : σ ≤ σ') (hTT : T ≤ T')
    (h : Invests σ Δ T k) : Invests σ' Δ T' k := by
  unfold Invests at *
  have h1 : σ * Δ * T ≤ σ' * Δ * T := by
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσσ hΔ) hT0
  have h2 : σ' * Δ * T ≤ σ' * Δ * T' := mul_le_mul_of_nonneg_left hTT (mul_nonneg (le_trans hσ hσσ) hΔ)
  linarith

theorem ror_never_invests {Δ T k : ℝ} (hk : 0 < k) : ¬ Invests 0 Δ T k := by
  unfold Invests; simp; linarith

theorem lag_short_loses {Δ T L : ℝ} (hΔ : 0 < Δ) (hTL : T < L) :
    ∃ k, k ≤ Δ * L ∧ ¬ Invests 1 Δ T k := by
  refine ⟨Δ * L, le_rfl, ?_⟩
  unfold Invests
  have : Δ * T < Δ * L := mul_lt_mul_of_pos_left hTL hΔ
  linarith

theorem quality_cut_iff {σq π f : ℝ} : (0 < σq - π * f) ↔ π * f < σq := by
  constructor <;> intro h <;> linarith

end RateOfReturn

section RorVeil

variable {W : World} {C : Contract W}

theorem ror_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lRor lCap : C.Law} {x Wst e : ℝ} (hS : Contract.SharesGain C G lRor lCap)
    (hR : Contract.Surplus C G k0 lRor (x - Wst)) (hCp : Contract.Surplus C G k0 lCap (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lRor s b ≤ C.welfare lCap s b) (he : e < Wst) : ¬ C.Justified lRor :=
  hS.not_justified_of_surplus hR hCp hout (by linarith)

theorem ror_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lRor lCap : C.Law}
    {x Wst e : ℝ} (hT : Contract.Transfers C G) (hC : lCap ∈ C.feasible)
    (hR : Contract.Surplus C G k0 lRor (x - Wst)) (hCp : Contract.Surplus C G k0 lCap (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lRor s b ≤ C.welfare lCap s b) (he : e < Wst) : ¬ C.Justified lRor :=
  ror_not_justified_of_sharesGain
    (hT.sharesGain hC (Contract.Surplus.toWaste hR hCp hout (by linarith)).le) hR hCp hout he

end RorVeil

section HiddenCosts

theorem info_rent {θL θH qL qH tL tH : ℝ} (hIR : 0 ≤ tH - θH * qH) (hIC : tH - θL * qH ≤ tL - θL * qL) :
    (θH - θL) * qH ≤ tL - θL * qL := by
  nlinarith

theorem ic_monotone {θL θH qL qH tL tH : ℝ} (hθ : θL < θH) (hICL : tH - θL * qH ≤ tL - θL * qL)
    (hICH : tL - θH * qL ≤ tH - θH * qH) : qH ≤ qL := by
  nlinarith

noncomputable def bmW (a lam ν Δ θH q : ℝ) : ℝ := (1 - ν) * (a * q - q ^ 2 / 2 - (1 + lam) * θH * q) - ν * lam * Δ * q

noncomputable def qStar (a lam ν Δ θH : ℝ) : ℝ := a - (1 + lam) * θH - ν * lam * Δ / (1 - ν)

theorem bm_optimal {a lam ν Δ θH : ℝ} (hν1 : ν < 1) (q : ℝ) :
    bmW a lam ν Δ θH q = bmW a lam ν Δ θH (qStar a lam ν Δ θH) - (1 - ν) * (q - qStar a lam ν Δ θH) ^ 2 / 2 ∧
      bmW a lam ν Δ θH q ≤ bmW a lam ν Δ θH (qStar a lam ν Δ θH) := by
  have h1 : (1 - ν) ≠ 0 := by linarith
  have hq : (1 - ν) * qStar a lam ν Δ θH = (1 - ν) * (a - (1 + lam) * θH) - ν * lam * Δ := by
    unfold qStar; field_simp
  have key : bmW a lam ν Δ θH q =
      bmW a lam ν Δ θH (qStar a lam ν Δ θH) - (1 - ν) * (q - qStar a lam ν Δ θH) ^ 2 / 2 := by
    unfold bmW
    linear_combination (qStar a lam ν Δ θH - q) * hq
  refine ⟨key, ?_⟩
  rw [key]
  have : 0 ≤ (1 - ν) * (q - qStar a lam ν Δ θH) ^ 2 / 2 := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  linarith

theorem bm_distorts {a lam ν Δ θH : ℝ} (hlam : 0 < lam) (hν : 0 < ν) (hν1 : ν < 1) (hΔ : 0 < Δ) :
    qStar a lam ν Δ θH < a - (1 + lam) * θH := by
  unfold qStar
  have : 0 < ν * lam * Δ / (1 - ν) := by
    apply div_pos (by positivity) (by linarith)
  linarith

theorem bm_top_efficient {a lam ν θL : ℝ} (hν : 0 ≤ ν) (q : ℝ) :
    ν * (a * q - q ^ 2 / 2 - (1 + lam) * θL * q) ≤
      ν * (a * (a - (1 + lam) * θL) - (a - (1 + lam) * θL) ^ 2 / 2 - (1 + lam) * θL * (a - (1 + lam) * θL)) := by
  apply mul_le_mul_of_nonneg_left _ hν
  nlinarith [sq_nonneg (q - (a - (1 + lam) * θL))]

theorem bm_needed_lambda {a ν Δ θH : ℝ} : qStar a 0 ν Δ θH = a - (1 + 0) * θH := by
  unfold qStar; simp

theorem bm_needed_info {a lam ν θH : ℝ} : qStar a lam ν 0 θH = a - (1 + lam) * θH := by
  unfold qStar; simp

theorem fixed_effort (e : ℝ) : e - e ^ 2 / 2 ≤ 1 - 1 ^ 2 / 2 := by
  nlinarith [sq_nonneg (e - 1)]

theorem costPlus_effort (e : ℝ) : -(e ^ 2 / 2) ≤ -((0 : ℝ) ^ 2 / 2) := by
  nlinarith [sq_nonneg e]

theorem fixed_participation {P βL βH : ℝ} (hP : P = βH - 1 / 2) :
    P - βH + 1 / 2 = 0 ∧ P - βL + 1 / 2 = βH - βL := by
  subst hP; constructor <;> ring

noncomputable def fixedW (lam ν βL βH : ℝ) : ℝ :=
  ν * (-(1 + lam) * (βH - 1 / 2) + ((βH - 1 / 2) - βL + 1 / 2)) +
    (1 - ν) * (-(1 + lam) * (βH - 1 / 2) + ((βH - 1 / 2) - βH + 1 / 2))

noncomputable def costPlusW (lam ν βL βH : ℝ) : ℝ := ν * (-(1 + lam) * βL) + (1 - ν) * (-(1 + lam) * βH)

theorem power_tradeoff (lam ν βL βH : ℝ) :
    fixedW lam ν βL βH - costPlusW lam ν βL βH = (1 + lam) / 2 - lam * ν * (βH - βL) ∧
      (costPlusW lam ν βL βH < fixedW lam ν βL βH ↔ lam * ν * (βH - βL) < (1 + lam) / 2) := by
  have h : fixedW lam ν βL βH - costPlusW lam ν βL βH = (1 + lam) / 2 - lam * ν * (βH - βL) := by
    unfold fixedW costPlusW; ring
  exact ⟨h, by constructor <;> intro h' <;> linarith⟩

theorem power_tradeoff_example :
    costPlusW 0 (1 / 2) 1 4 < fixedW 0 (1 / 2) 1 4 ∧ fixedW 1 (1 / 2) 1 4 < costPlusW 1 (1 / 2) 1 4 := by
  unfold fixedW costPlusW; constructor <;> norm_num

end HiddenCosts

section Access

theorem ecpr_margin (P cI a0 : ℝ) : a0 + (P - cI - a0) = P - cI := by ring

theorem ecpr_admits_iff {P cI cE : ℝ} : 0 ≤ P - (P - cI) - cE ↔ cE ≤ cI := by
  constructor <;> intro h <;> linarith

theorem costAccess_admits_iff {P cI cE a0 : ℝ} : 0 ≤ P - a0 - cE ↔ cE ≤ cI + (P - cI - a0) := by
  constructor <;> intro h <;> linarith

theorem costAccess_admits_inefficient {P cI a0 : ℝ} (hm : 0 < P - cI - a0) :
    cI < cI + (P - cI - a0) / 2 ∧ 0 ≤ P - a0 - (cI + (P - cI - a0) / 2) := by
  constructor <;> linarith

theorem entry_cost_change (Q qE a0 cI cE : ℝ) :
    ((a0 + cI) * (Q - qE) + (a0 + cE) * qE) - (a0 + cI) * Q = (cE - cI) * qE := by ring

theorem ecpr_funds_network (m Q qE F : ℝ) : m * (Q - qE) + m * qE - F = m * Q - F := by ring

theorem costAccess_deficit {m Q qE F : ℝ} (hF : m * Q = F) : m * (Q - qE) - F = -(m * qE) := by
  linear_combination hF

theorem entrant_price_floor (P cI cE a0 : ℝ) :
    (P - (cI - cE)) - (a0 + cE) = P - cI - a0 := by ring

end Access

section AccessVeil

variable {W : World} {C : Contract W}

theorem costAccess_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lCost lEcpr : C.Law} {x cE cI qE e : ℝ} (hS : Contract.SharesGain C G lCost lEcpr)
    (hC : Contract.Surplus C G k0 lCost (x - (cE - cI) * qE)) (hEc : Contract.Surplus C G k0 lEcpr (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lCost s b ≤ C.welfare lEcpr s b) (he : e < (cE - cI) * qE) :
    ¬ C.Justified lCost :=
  hS.not_justified_of_surplus hC hEc hout (by linarith)

theorem costAccess_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lCost lEcpr : C.Law}
    {x cE cI qE e : ℝ} (hT : Contract.Transfers C G) (hE : lEcpr ∈ C.feasible)
    (hC : Contract.Surplus C G k0 lCost (x - (cE - cI) * qE)) (hEc : Contract.Surplus C G k0 lEcpr (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lCost s b ≤ C.welfare lEcpr s b) (he : e < (cE - cI) * qE) :
    ¬ C.Justified lCost :=
  costAccess_not_justified_of_sharesGain
    (hT.sharesGain hE (Contract.Surplus.toWaste hC hEc hout (by linarith)).le) hC hEc hout he

end AccessVeil

section Ramsey

variable {ι : Type*}

noncomputable def dwl (s : Finset ι) (d m : ι → ℝ) : ℝ := ∑ i ∈ s, d i * m i ^ 2 / 2

noncomputable def rev (s : Finset ι) (q0 d m : ι → ℝ) : ℝ := ∑ i ∈ s, m i * (q0 i - d i * m i)

theorem ramsey_identity {s : Finset ι} {q0 d m ms : ι → ℝ} {μ : ℝ}
    (hR : ∀ i ∈ s, (1 + 2 * μ) * d i * ms i = μ * q0 i) :
    dwl s d m - dwl s d ms = ∑ i ∈ s, (1 / 2 + μ) * d i * (m i - ms i) ^ 2 + μ * (rev s q0 d m - rev s q0 d ms) := by
  unfold dwl rev
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  linear_combination (m i - ms i) * hR i hi

theorem ramsey_optimal {s : Finset ι} {q0 d m ms : ι → ℝ} {μ F : ℝ} (hμ : 0 ≤ μ) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hR : ∀ i ∈ s, (1 + 2 * μ) * d i * ms i = μ * q0 i) (hF : rev s q0 d ms = F) (hm : F ≤ rev s q0 d m) :
    dwl s d ms ≤ dwl s d m := by
  have h := ramsey_identity (m := m) hR
  have h1 : 0 ≤ ∑ i ∈ s, (1 / 2 + μ) * d i * (m i - ms i) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg (by linarith) (hd i hi)) (sq_nonneg _)
  have h2 : 0 ≤ μ * (rev s q0 d m - rev s q0 d ms) := mul_nonneg hμ (by linarith)
  linarith

theorem ramsey_strict {s : Finset ι} {q0 d m ms : ι → ℝ} {μ F : ℝ} (hμ : 0 ≤ μ) (hd : ∀ i ∈ s, 0 < d i)
    (hR : ∀ i ∈ s, (1 + 2 * μ) * d i * ms i = μ * q0 i) (hF : rev s q0 d ms = F) (hm : F ≤ rev s q0 d m)
    {j : ι} (hj : j ∈ s) (hne : m j ≠ ms j) : dwl s d ms < dwl s d m := by
  have h := ramsey_identity (m := m) hR
  have hpos : 0 < (1 / 2 + μ) * d j * (m j - ms j) ^ 2 :=
    mul_pos (mul_pos (by linarith) (hd j hj)) (by
      have : m j - ms j ≠ 0 := sub_ne_zero.2 hne
      positivity)
  have h1 : 0 < ∑ i ∈ s, (1 / 2 + μ) * d i * (m i - ms i) ^ 2 := by
    apply lt_of_lt_of_le hpos
    exact Finset.single_le_sum (f := fun i => (1 / 2 + μ) * d i * (m i - ms i) ^ 2)
      (fun i hi => mul_nonneg (mul_nonneg (by linarith) (hd i hi).le) (sq_nonneg _)) hj
  have h2 : 0 ≤ μ * (rev s q0 d m - rev s q0 d ms) := mul_nonneg hμ (by linarith)
  linarith

theorem ramsey_inverse_elasticity {q0 d m c μ : ℝ} (hμ : 0 ≤ μ) (hp : 0 < c + m) (hq : 0 < q0 - d * m)
    (hR : (1 + 2 * μ) * d * m = μ * q0) :
    m / (c + m) * (d * (c + m) / (q0 - d * m)) = μ / (1 + μ) := by
  have h1 : (1 + μ) ≠ 0 := by linarith
  have hp' : c + m ≠ 0 := hp.ne'
  have hq' : q0 - d * m ≠ 0 := hq.ne'
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hp' hq') h1]
  linear_combination (c + m) * hR

theorem ramsey_markup_eq {q0 d m μ : ℝ} (hμ : 0 ≤ μ) (hd : 0 < d) (hR : (1 + 2 * μ) * d * m = μ * q0) :
    m = μ * q0 / ((1 + 2 * μ) * d) := by
  have : (1 + 2 * μ) * d ≠ 0 := by positivity
  rw [eq_div_iff this]; linarith

theorem two_part_covers {U : Finset ι} {F : ℝ} {cs : ι → ℝ} (hU : U.Nonempty) (hcs : ∀ i ∈ U, F / U.card ≤ cs i) :
    ∑ _i ∈ U, F / U.card = F ∧ ∀ i ∈ U, 0 ≤ cs i - F / U.card := by
  refine ⟨?_, fun i hi => by linarith [hcs i hi]⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  field_simp

theorem two_part_excludes {f csi : ℝ} (hlt : csi < f) : csi - f < 0 := by linarith

end Ramsey

section RamseyVeil

variable {W : World} {C : Contract W}

theorem uniform_markup_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lU lR : C.Law} {x Du Dr e : ℝ} (hS : Contract.SharesGain C G lU lR)
    (hUs : Contract.Surplus C G k0 lU (x - Du)) (hRs : Contract.Surplus C G k0 lR (x - Dr - e))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lR s b) (he : Dr + e < Du) : ¬ C.Justified lU :=
  hS.not_justified_of_surplus hUs hRs hout (by linarith)

theorem uniform_markup_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lU lR : C.Law}
    {x Du Dr e : ℝ} (hT : Contract.Transfers C G) (hR : lR ∈ C.feasible)
    (hUs : Contract.Surplus C G k0 lU (x - Du)) (hRs : Contract.Surplus C G k0 lR (x - Dr - e))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lR s b) (he : Dr + e < Du) : ¬ C.Justified lU :=
  uniform_markup_not_justified_of_sharesGain
    (hT.sharesGain hR (Contract.Surplus.toWaste hUs hRs hout (by linarith)).le) hUs hRs hout he

theorem ramsey_not_superior_of_regressive {lR lU : C.Law} {m : ℝ} (hR : C.Regressive lR lU m)
    (hloss : ∃ s b, C.welfare lR s b < C.welfare lU s b) : ¬ C.Superior lR lU :=
  Contract.not_superior_of_regressive hR hloss

end RamseyVeil

section Universal

theorem cream_skim {cI cE m : ℝ} (h : cE < cI + m) :
    ∃ p, p < cI + m ∧ 0 < p - cE := ⟨(cE + (cI + m)) / 2, by linarith, by linarith⟩

theorem direct_entry_iff {cI cE : ℝ} : (∃ p, p ≤ cI ∧ 0 < p - cE) ↔ cE < cI := by
  constructor
  · rintro ⟨p, hp, h⟩; linarith
  · intro h; exact ⟨cI, le_rfl, by linarith⟩

theorem subsidy_pigou {v k eN sub : ℝ} (h : sub = eN) : (k ≤ v + sub ↔ k ≤ v + eN) := by subst h; rfl

theorem oversubsidy_waste {k eN sub : ℝ} (h : eN < sub) : ∃ v, k ≤ v + sub ∧ v + eN < k :=
  ⟨k - sub, by linarith, by linarith⟩

theorem cash_weakly_better {u : ℝ → ℝ} {Y : Set ℝ} {p σ x xc : ℝ} (hx : x ∈ Y)
    (hc : ∀ y ∈ Y, u y - p * y + σ * x ≤ u xc - p * xc + σ * x) :
    u x - (p - σ) * x ≤ u xc - p * xc + σ * x := by
  have := hc x hx
  linarith

end Universal

section UniversalVeil

variable {W : World} {C : Contract W}

theorem crossSubsidy_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lX lD : C.Law} {x Dx lam S e : ℝ} (hS : Contract.SharesGain C G lX lD)
    (hXs : Contract.Surplus C G k0 lX (x - Dx)) (hDs : Contract.Surplus C G k0 lD (x - (lam * S + e)))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lD s b) (he : lam * S + e < Dx) : ¬ C.Justified lX :=
  hS.not_justified_of_surplus hXs hDs hout (by linarith)

theorem crossSubsidy_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lD : C.Law}
    {x Dx lam S e : ℝ} (hT : Contract.Transfers C G) (hD : lD ∈ C.feasible)
    (hXs : Contract.Surplus C G k0 lX (x - Dx)) (hDs : Contract.Surplus C G k0 lD (x - (lam * S + e)))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lD s b) (he : lam * S + e < Dx) : ¬ C.Justified lX :=
  crossSubsidy_not_justified_of_sharesGain
    (hT.sharesGain hD (Contract.Surplus.toWaste hXs hDs hout (by linarith)).le) hXs hDs hout he

end UniversalVeil

namespace Models

open Worlds.Gen3 (world B3 econS econS_value econS_badMinority allocC allocC_transfers)

noncomputable def lRor : Fin 3 → B3 → ℝ := fun _ => ![-2, 0, 0]

noncomputable def lCap : Fin 3 → B3 → ℝ := fun _ => ![-1, 0, 0]

theorem ror_consistent : ¬ (allocC fun _ => 0).Justified lRor ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine ror_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lCap := lCap) (x := 0) (Wst := 2) (e := 1)
    (allocC_transfers _) (fun s => ⟨by norm_num [lCap], by norm_num [lCap]⟩) (fun s => ?_) (fun s => ?_)
    (fun s b hb => ?_) (by norm_num)
  · norm_num [Contract.total, lRor]
  · norm_num [Contract.total, lCap]
  · fin_cases b <;> simp_all [lRor, lCap]

noncomputable def lCostA : Fin 3 → B3 → ℝ := fun _ => ![0, -3, 0]

noncomputable def lEcprA : Fin 3 → B3 → ℝ := fun _ => ![0, -1, 0]

theorem access_consistent : ¬ (allocC fun _ => 0).Justified lCostA ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine costAccess_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lEcpr := lEcprA) (x := 0) (cE := 2) (cI := 1)
    (qE := 3) (e := 1) (allocC_transfers _) (fun s => ⟨by norm_num [lEcprA], by norm_num [lEcprA]⟩) (fun s => ?_)
    (fun s => ?_) (fun s b hb => ?_) (by norm_num)
  · norm_num [Contract.total, lCostA]
  · norm_num [Contract.total, lEcprA]
  · fin_cases b <;> simp_all [lCostA, lEcprA]

noncomputable def wRam (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![0, 0, 5] b else ![1, 0, 3] b

noncomputable abbrev ramC : Contract world := econS Bool Set.univ wRam

theorem ram_regressive : Regressive ramC true false 1 := by
  intro s b
  fin_cases b <;> norm_num [Sorted, wRam]

theorem ramsey_needs_transfers :
    (∑ b : B3, wRam false 0 b < ∑ b : B3, wRam true 0 b) ∧ ramC.Justified false ∧ ramC.Justified true ∧
      BadMinority ramC := by
  refine ⟨by norm_num [Fin.sum_univ_three, wRam], ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, econS_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · exact ramsey_not_superior_of_regressive ram_regressive ⟨0, 0, by norm_num [wRam]⟩
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wRam]
    · exact superior_irrefl _

end Models

@[deprecated (since := "2026-12-11")] alias lower_surplus_not_justified := Contract.Transfers.not_justified_of_surplus

end Lex.Utilities
