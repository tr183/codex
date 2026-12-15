import Lex.ThreeActors
import Lex.Speech
import Lex.GeneralTheorems
import Lex.SharesGain

open Finset

namespace Lex.CostBenefit

open Contract

section Method

variable {W : World} {C : Contract W}

theorem cba_iff_of_separated {t : ℝ} {l l' : C.Law} (hsep : ∀ b, Courts.Separated C t l' l b) :
    C.Prefers l l' ↔ ∀ᶠ T in Filter.atTop, 0 ≤ netGain C l l' T := by
  rw [Courts.prefers_iff_of_separated hsep]
  constructor
  · intro h
    filter_upwards [h] with T hT
    have := value_id_sub (C := C) l l' T
    linarith
  · intro h
    filter_upwards [h] with T hT
    have := value_id_sub (C := C) l l' T
    linarith

theorem cba_superior_of_separated {t : ℝ} {l l' : C.Law} (hsep : ∀ b, Courts.Separated C t l' l b)
    (hnet : ∀ᶠ T in Filter.atTop, 0 < netGain C l l' T) : C.Superior l l' :=
  Courts.superior_of_separated hsep (hnet.mono fun T hT => by
    have := value_id_sub (C := C) l l' T
    linarith)

theorem cba_compensated_of_sharesGain {G : Finset W.Being} {l l' : C.Law} (hS : Contract.SharesGain C G l' l)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare l s b) (hgt : ∃ s, total C G l' s < total C G l s) :
    ¬ C.Justified l' :=
  hS.not_justified hout hgt

theorem cba_compensated {G : Finset W.Being} {l l' : C.Law} (hT : Transfers C G) (hl : l ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare l s b)
    (hge : ∀ s, total C G l' s ≤ total C G l s) (hgt : ∃ s, total C G l' s < total C G l s) :
    ¬ C.Justified l' :=
  cba_compensated_of_sharesGain (hT.sharesGain hl hge) hout hgt

noncomputable def weightedNet (C : Contract W) {φ : ℝ → ℝ} (hφ : Chooser φ) (lw : C.Law) (l l' : C.Law) (T : ℕ) :
    ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T,
    C.prob s * C.chance b * (distWeight hφ (C.welfare lw s b) * (C.welfare l s b - C.welfare l' s b))

theorem weighted_bracket {φ : ℝ → ℝ} (hφ : Chooser φ) (l l' : C.Law) (T : ℕ) :
    weightedNet C hφ l l l' T ≤ C.value T φ l - C.value T φ l' ∧
      C.value T φ l - C.value T φ l' ≤ weightedNet C hφ l' l l' T := by
  rw [value_sub_eq]
  constructor
  · refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => ?_
    have h := distWeight_spec hφ (C.welfare l s b) (C.welfare l' s b)
    exact mul_le_mul_of_nonneg_left (by linarith) (weight_pos s b).le
  · refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => ?_
    have h := distWeight_spec hφ (C.welfare l' s b) (C.welfare l s b)
    exact mul_le_mul_of_nonneg_left (by linarith) (weight_pos s b).le

theorem prefers_of_weighted {l l' : C.Law}
    (h : ∀ᶠ T in Filter.atTop, ∀ φ (hφ : Chooser φ), 0 ≤ weightedNet C hφ l l l' T) : C.Prefers l l' :=
  h.mono fun T hT φ hφ => by linarith [hT φ hφ, (weighted_bracket hφ l l' T).1]

theorem not_superior_of_weighted {φ : ℝ → ℝ} (hφ : Chooser φ) {l l' : C.Law}
    (h : ∀ᶠ T in Filter.atTop, weightedNet C hφ l' l l' T < 0) : ¬ C.Superior l l' :=
  not_superior_of_lt hφ (h.mono fun T hT => by linarith [(weighted_bracket hφ l l' T).2])

end Method

section Life

variable {W : World} {C : Contract W}

theorem delta_single_eq {x y : W.Being} {l₁ l₁' l₂ l₂' : C.Law} (hc : C.chance x = C.chance y)
    (h : ∀ s, C.welfare l₁ s x = C.welfare l₂ s y) (h' : ∀ s, C.welfare l₁' s x = C.welfare l₂' s y)
    (φ : ℝ → ℝ) : delta C {x} φ l₁ l₁' = delta C {y} φ l₂ l₂' := by
  simp only [delta, Finset.sum_singleton, hc, h, h']

theorem value_change_eq {x y : W.Being} {l₁ l₁' l₂ l₂' : C.Law} (hc : C.chance x = C.chance y)
    (h : ∀ s, C.welfare l₁ s x = C.welfare l₂ s y) (h' : ∀ s, C.welfare l₁' s x = C.welfare l₂' s y)
    (h₁ : ∀ s b, b ∉ ({x} : Finset W.Being) → C.welfare l₁ s b = C.welfare l₁' s b)
    (h₂ : ∀ s b, b ∉ ({y} : Finset W.Being) → C.welfare l₂ s b = C.welfare l₂' s b) (φ : ℝ → ℝ) :
    ∀ᶠ T in Filter.atTop, C.value T φ l₁ - C.value T φ l₁' = C.value T φ l₂ - C.value T φ l₂' := by
  filter_upwards [eventually_value_sub {x} h₁ φ, eventually_value_sub {y} h₂ φ] with T e1 e2
  rw [e1, e2, delta_single_eq hc h h' φ]

theorem delta_kind_blind {x y : W.Being} (hx : W.kind x ≠ .animal) (hy : W.kind y ≠ .animal)
    (hcx : copies x = 1) (hcy : copies y = 1) {l₁ l₁' l₂ l₂' : C.Law}
    (h : ∀ s, C.welfare l₁ s x = C.welfare l₂ s y) (h' : ∀ s, C.welfare l₁' s x = C.welfare l₂' s y)
    (φ : ℝ → ℝ) : delta C {x} φ l₁ l₁' = delta C {y} φ l₂ l₂' :=
  delta_single_eq (chance_eq_of_single hx hy hcx hcy) h h' φ

theorem life_value_ratio {φ : ℝ → ℝ} (hφ : Chooser φ) {d yP yR : ℝ} (hd : d ≤ yP) (hPR : yP ≤ yR) :
    (φ yR - φ d) * (yP - d) ≤ (φ yP - φ d) * (yR - d) := by
  have := chord hφ.2 hd hPR
  nlinarith [this]

theorem life_value_min {d t yP yR : ℝ} (hdt : d ≤ t) (htP : t ≤ yP) (hPR : yP ≤ yR) :
    min yR t - min d t = t - d ∧ min yP t - min d t = t - d := by
  rw [min_eq_right (htP.trans hPR), min_eq_left hdt, min_eq_right htP]
  exact ⟨rfl, rfl⟩

theorem wtp_util {p Δ y d m : ℝ} (hpos : 0 < p + Δ) :
    (p + Δ) * (y - m) + (1 - p - Δ) * d = p * y + (1 - p) * d ↔ m = Δ * (y - d) / (p + Δ) := by
  rw [eq_div_iff hpos.ne']
  constructor <;> intro h <;> linarith

theorem growth_discount {φ : ℝ → ℝ} (hφ : Chooser φ) {a c b B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (h1 : a - c ≤ b) (h2 : a ≤ b + B) :
    (φ (b + B) - φ b) * c ≤ (φ a - φ (a - c)) * B := by
  have := gain_loss hφ (x := a - c) (g := c) (y := b + B) (d := B) hc hB (by linarith) (by linarith)
  simp only [add_sub_cancel_right, sub_add_cancel] at this
  exact this

theorem poorer_future_premium {φ : ℝ → ℝ} (hφ : Chooser φ) {a c b B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (h1 : b ≤ a - c) (h2 : b + B ≤ a) :
    (φ a - φ (a - c)) * B ≤ (φ (b + B) - φ b) * c := by
  have := Chooser.secant_le' hφ (x₁ := b) (y₁ := b + B) (x₂ := a - c) (y₂ := a) (by linarith) (by linarith) h1 h2
  linarith

theorem richer_future {l l' : C.Law} {m : ℝ} (hR : Regressive C l l' m) :
    ((∀ᶠ T in Filter.atTop, netGain C l l' T ≤ 0) → C.Prefers l' l) ∧
      ((∃ s b, C.welfare l s b < C.welfare l' s b) → ¬ C.Superior l l') :=
  ⟨prefers_of_regressive hR, not_superior_of_regressive hR⟩

end Life

section Regulation

noncomputable def liabPerHarm (q A h : ℝ) : ℝ := q * min h A

abbrev Deters (c Δb q A h : ℝ) : Prop := c ≤ Δb * liabPerHarm q A h

theorem liabPerHarm_le {q A h : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hh : 0 ≤ h) : liabPerHarm q A h ≤ h := by
  unfold liabPerHarm
  calc q * min h A ≤ q * h := mul_le_mul_of_nonneg_left (min_le_left _ _) hq0
    _ ≤ 1 * h := mul_le_mul_of_nonneg_right hq1 hh
    _ = h := one_mul h

theorem deterrence_gap {Δb Δ q A h : ℝ} (hΔb0 : 0 ≤ Δb) (hΔb : Δb ≤ Δ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hh : 0 ≤ h) : Δb * liabPerHarm q A h ≤ Δ * h :=
  (mul_le_mul_of_nonneg_left (liabPerHarm_le hq0 hq1 hh) hΔb0).trans (mul_le_mul_of_nonneg_right hΔb hh)

theorem deters_iff_of_full {c Δ A h : ℝ} (hA : h ≤ A) : Deters c Δ 1 A h ↔ c ≤ Δ * h := by
  simp [Deters, liabPerHarm, min_eq_left hA]

noncomputable def costLiab (c p₀ p₁ h k : ℝ) (care : Bool) : ℝ := if care then c + p₁ * (h + k) else p₀ * (h + k)

noncomputable def costReg (c p₁ h r : ℝ) : ℝ := c + p₁ * h + r

noncomputable def liabCare (c Δb q A h : ℝ) : Bool := decide (Deters c Δb q A h)

theorem reg_lt_iff_of_not_deters {c p₀ p₁ h k r : ℝ} :
    costReg c p₁ h r < costLiab c p₀ p₁ h k false ↔ c + r < (p₀ - p₁) * h + p₀ * k := by
  simp only [costReg, costLiab, Bool.false_eq_true, ↓reduceIte]
  constructor <;> intro hx <;> linarith

theorem liab_le_iff_of_deters {c p₀ p₁ h k r : ℝ} :
    costLiab c p₀ p₁ h k true ≤ costReg c p₁ h r ↔ p₁ * k ≤ r := by
  simp only [costReg, costLiab, ↓reduceIte]
  constructor <;> intro hx <;> linarith

theorem shavell {c Δb q A h p₀ p₁ k r : ℝ} :
    costReg c p₁ h r < costLiab c p₀ p₁ h k (liabCare c Δb q A h) ↔
      (¬ Deters c Δb q A h ∧ c + r < (p₀ - p₁) * h + p₀ * k) ∨ (Deters c Δb q A h ∧ r < p₁ * k) := by
  unfold liabCare
  by_cases hD : Deters c Δb q A h
  · rw [decide_eq_true hD]
    simp only [hD, not_true_eq_false, false_and, true_and, false_or]
    rw [← not_le, liab_le_iff_of_deters, not_le]
  · rw [decide_eq_false hD, reg_lt_iff_of_not_deters]
    simp only [hD, not_false_eq_true, true_and, false_and, or_false]

variable {W : World} {C : Contract W}

end Regulation

section Instruments

noncomputable def wz (b₀ β c₀ γ θ q : ℝ) : ℝ := b₀ * q - β * q ^ 2 / 2 - (c₀ + θ) * q - γ * q ^ 2 / 2

noncomputable def qStar (b₀ β c₀ γ : ℝ) : ℝ := (b₀ - c₀) / (β + γ)

noncomputable def qPrice (b₀ β c₀ γ θ : ℝ) : ℝ := qStar b₀ β c₀ γ - θ / γ

noncomputable def firstBest (b₀ β c₀ γ θ : ℝ) : ℝ := (b₀ - c₀ - θ) / (β + γ)

theorem firm_response {γ : ℝ} (hγ : 0 < γ) (p c₀ θ q : ℝ) :
    p * q - (c₀ + θ) * q - γ * q ^ 2 / 2 ≤
      p * ((p - c₀ - θ) / γ) - (c₀ + θ) * ((p - c₀ - θ) / γ) - γ * ((p - c₀ - θ) / γ) ^ 2 / 2 := by
  have key : p * ((p - c₀ - θ) / γ) - (c₀ + θ) * ((p - c₀ - θ) / γ) - γ * ((p - c₀ - θ) / γ) ^ 2 / 2 -
      (p * q - (c₀ + θ) * q - γ * q ^ 2 / 2) = γ / 2 * (q - (p - c₀ - θ) / γ) ^ 2 := by
    field_simp
    ring
  have := mul_nonneg (by positivity : (0 : ℝ) ≤ γ / 2) (sq_nonneg (q - (p - c₀ - θ) / γ))
  linarith

theorem price_response {b₀ β c₀ γ : ℝ} (hγ : γ ≠ 0) (θ : ℝ) :
    (c₀ + γ * qStar b₀ β c₀ γ - c₀ - θ) / γ = qPrice b₀ β c₀ γ θ := by
  unfold qPrice
  field_simp
  ring

theorem price_sub_quota {b₀ β c₀ γ : ℝ} (hγ : γ ≠ 0) (hβγ : β + γ ≠ 0) (θ : ℝ) :
    wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) - wz b₀ β c₀ γ θ (qStar b₀ β c₀ γ) = θ ^ 2 * (γ - β) / (2 * γ ^ 2) := by
  unfold wz qPrice qStar
  field_simp
  ring

theorem prices_ge {b₀ β c₀ γ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hβγ : β ≤ γ) (θ : ℝ) :
    wz b₀ β c₀ γ θ (qStar b₀ β c₀ γ) ≤ wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) := by
  have e := price_sub_quota (b₀ := b₀) (c₀ := c₀) hγ.ne' (by linarith : β + γ ≠ 0) θ
  have : 0 ≤ θ ^ 2 * (γ - β) / (2 * γ ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg θ) (by linarith)) (by positivity)
  linarith

theorem quota_ge {b₀ β c₀ γ : ℝ} (hγ : 0 < γ) (hβγ : γ ≤ β) (θ : ℝ) :
    wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) ≤ wz b₀ β c₀ γ θ (qStar b₀ β c₀ γ) := by
  have e := price_sub_quota (b₀ := b₀) (c₀ := c₀) hγ.ne' (by linarith : β + γ ≠ 0) θ
  have : θ ^ 2 * (γ - β) / (2 * γ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg θ) (by linarith)) (by positivity)
  linarith

theorem price_sub_quota_ne {b₀ β c₀ γ θ : ℝ} (hγ : γ ≠ 0) (hβγ : β + γ ≠ 0) (hθ : θ ≠ 0) (hne : β ≠ γ) :
    wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) - wz b₀ β c₀ γ θ (qStar b₀ β c₀ γ) ≠ 0 := by
  rw [price_sub_quota hγ hβγ]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hθ) (sub_ne_zero.2 (Ne.symm hne)))
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hγ))

theorem weitzman_mean {σ : Type*} {S : Finset σ} (π : σ → ℝ) (θ : σ → ℝ) {b₀ β c₀ γ : ℝ} (hγ : γ ≠ 0)
    (hβγ : β + γ ≠ 0) :
    ∑ s ∈ S, π s * (wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)) - wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ)) =
      (γ - β) / (2 * γ ^ 2) * ∑ s ∈ S, π s * θ s ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [price_sub_quota hγ hβγ]
  ring

theorem le_firstBest {b₀ β c₀ γ : ℝ} (hβγ : 0 < β + γ) (θ q : ℝ) :
    wz b₀ β c₀ γ θ q ≤ wz b₀ β c₀ γ θ (firstBest b₀ β c₀ γ θ) := by
  have key : wz b₀ β c₀ γ θ (firstBest b₀ β c₀ γ θ) - wz b₀ β c₀ γ θ q =
      (β + γ) / 2 * (q - firstBest b₀ β c₀ γ θ) ^ 2 := by
    unfold wz firstBest
    field_simp
    ring
  have := mul_nonneg (by positivity : (0 : ℝ) ≤ (β + γ) / 2) (sq_nonneg (q - firstBest b₀ β c₀ γ θ))
  linarith

noncomputable def qHybrid (b₀ β c₀ γ a θ : ℝ) : ℝ :=
  if a < θ then qStar b₀ β c₀ γ - (θ - a) / γ else if θ < -a then qStar b₀ β c₀ γ - (θ + a) / γ
  else qStar b₀ β c₀ γ

theorem qHybrid_zero (b₀ β c₀ γ θ : ℝ) : qHybrid b₀ β c₀ γ 0 θ = qPrice b₀ β c₀ γ θ := by
  unfold qHybrid qPrice
  split_ifs with h1 h2
  · ring
  · ring
  · have : θ = 0 := by linarith
    subst this
    ring

theorem qHybrid_quota {b₀ β c₀ γ a θ : ℝ} (h : |θ| ≤ a) : qHybrid b₀ β c₀ γ a θ = qStar b₀ β c₀ γ := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h1' : ¬ a < θ := not_lt.2 h2
  have h2' : ¬ θ < -a := not_lt.2 h1
  unfold qHybrid
  simp [h1', h2']

variable {W : World} {C : Contract W}

theorem quota_not_justified_of_sharesGain {G : Finset W.Being} {lQ lP : C.Law} {κ θ : C.State → ℝ}
    {b₀ β c₀ γ : ℝ} (hS : Contract.SharesGain C G lQ lP) (hγ : 0 < γ) (hβ : 0 ≤ β) (hβγ : β < γ)
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lP s b)
    (hQ : ∀ s, Contract.total C G lQ s = κ s + wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ))
    (hPt : ∀ s, Contract.total C G lP s = κ s + wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)))
    (hθ : ∃ s, θ s ≠ 0) : ¬ C.Justified lQ := by
  refine hS.not_justified hout ?_
  obtain ⟨s, hs⟩ := hθ
  refine ⟨s, ?_⟩
  rw [hQ, hPt]
  have h1 := prices_ge (b₀ := b₀) (c₀ := c₀) hγ hβ hβγ.le (θ s)
  have h2 := price_sub_quota_ne (b₀ := b₀) (c₀ := c₀) hγ.ne' (by linarith) hs hβγ.ne
  have h3 : wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ) < wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)) :=
    lt_of_le_of_ne h1 fun e => h2 (by rw [e]; ring)
  linarith

theorem quota_not_justified {G : Finset W.Being} {lQ lP : C.Law} {κ θ : C.State → ℝ} {b₀ β c₀ γ : ℝ}
    (hT : Transfers C G) (hP : lP ∈ C.feasible) (hγ : 0 < γ) (hβ : 0 ≤ β) (hβγ : β < γ)
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lP s b)
    (hQ : ∀ s, total C G lQ s = κ s + wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ))
    (hPt : ∀ s, total C G lP s = κ s + wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)))
    (hθ : ∃ s, θ s ≠ 0) : ¬ C.Justified lQ := by
  refine quota_not_justified_of_sharesGain (hT.sharesGain hP fun s => ?_) hγ hβ hβγ hout hQ hPt hθ
  rw [hQ, hPt]
  linarith [prices_ge (b₀ := b₀) (c₀ := c₀) hγ hβ hβγ.le (θ s)]

theorem price_not_justified_of_sharesGain {G : Finset W.Being} {lQ lP : C.Law} {κ θ : C.State → ℝ}
    {b₀ β c₀ γ : ℝ} (hS : Contract.SharesGain C G lP lQ) (hγ : 0 < γ) (hβγ : γ < β)
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lQ s b)
    (hQ : ∀ s, total C G lQ s = κ s + wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ))
    (hPt : ∀ s, total C G lP s = κ s + wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)))
    (hθ : ∃ s, θ s ≠ 0) : ¬ C.Justified lP := by
  refine hS.not_justified hout ?_
  obtain ⟨s, hs⟩ := hθ
  refine ⟨s, ?_⟩
  rw [hQ, hPt]
  have h1 := quota_ge (b₀ := b₀) (c₀ := c₀) hγ hβγ.le (θ s)
  have h2 := price_sub_quota_ne (b₀ := b₀) (c₀ := c₀) hγ.ne' (by linarith) hs hβγ.ne'
  have h3 : wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)) < wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ) :=
    lt_of_le_of_ne h1 fun e => h2 (by rw [e]; ring)
  linarith

theorem price_not_justified {G : Finset W.Being} {lQ lP : C.Law} {κ θ : C.State → ℝ} {b₀ β c₀ γ : ℝ}
    (hT : Transfers C G) (hQf : lQ ∈ C.feasible) (hγ : 0 < γ) (hβγ : γ < β)
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lQ s b)
    (hQ : ∀ s, total C G lQ s = κ s + wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ))
    (hPt : ∀ s, total C G lP s = κ s + wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)))
    (hθ : ∃ s, θ s ≠ 0) : ¬ C.Justified lP := by
  refine price_not_justified_of_sharesGain (hT.sharesGain hQf fun s => ?_) hγ hβγ hout hQ hPt hθ
  rw [hQ, hPt]
  linarith [quota_ge (b₀ := b₀) (c₀ := c₀) hγ hβγ.le (θ s)]

end Instruments

section Commons

noncomputable def userW (a t x : ℝ) : ℝ := a * x - x ^ 2 / 2 - t * x

theorem user_best_response (a t x : ℝ) : userW a t x ≤ userW a t (a - t) := by
  unfold userW
  nlinarith [sq_nonneg (x - (a - t))]

noncomputable def commonsW (n : ℕ) (a h x : ℝ) : ℝ := a * x - x ^ 2 / 2 - ((n : ℝ) - 1) * h * x

theorem commons_symmetric (n : ℕ) (a h t x : ℝ) :
    userW a t x - h * (((n : ℝ) - 1) * x) + t * x = commonsW n a h x := by
  unfold userW commonsW
  ring

theorem commons_gain (n : ℕ) (a h t : ℝ) :
    commonsW n a h (a - ((n : ℝ) - 1) * h) - commonsW n a h (a - t) = (t - ((n : ℝ) - 1) * h) ^ 2 / 2 := by
  unfold commonsW
  ring

variable {W : World} {C : Contract W}

theorem charge_not_justified [Nonempty C.State] {G : Finset W.Being} {lO lC : C.Law} {n : ℕ} {a h t : ℝ}
    (hC : lC ∈ C.feasible) (ht : t ≠ ((n : ℝ) - 1) * h) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hO : ∀ s b, b ∈ G → C.welfare lO s b = commonsW n a h (a - t))
    (hCw : ∀ s b, b ∈ G → C.welfare lC s b = commonsW n a h (a - ((n : ℝ) - 1) * h))
    (hout : ∀ s b, b ∉ G → C.welfare lO s b ≤ C.welfare lC s b) : ¬ C.Justified lO := by
  have hgain : commonsW n a h (a - t) < commonsW n a h (a - ((n : ℝ) - 1) * h) := by
    have e := commons_gain n a h t
    have hne : t - ((n : ℝ) - 1) * h ≠ 0 := sub_ne_zero.2 ht
    have : 0 < (t - ((n : ℝ) - 1) * h) ^ 2 / 2 :=
      div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))) two_pos
    linarith
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact General.not_justified_of_group_const hO hCw hgain hout hb₀ s₀ hC

theorem openAccess_efficient_of_no_harm {n : ℕ} {a h : ℝ} (h0 : ((n : ℝ) - 1) * h = 0) :
    commonsW n a h (a - 0) = commonsW n a h (a - ((n : ℝ) - 1) * h) := by
  rw [h0]

end Commons

section EIA

variable {Θ X A : Type*} [Fintype Θ] [Fintype X] [Fintype A] [Nonempty A]

noncomputable def noInfo (P : Θ → X → ℝ) : Θ → Unit → ℝ := Speech.garble P (Speech.det fun _ : X => ())

noncomputable def voi (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) : ℝ :=
  Speech.value π u P - Speech.value π u (noInfo P)

theorem voi_nonneg (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) : 0 ≤ voi π u P :=
  sub_nonneg.2 (Speech.blackwell (Speech.stochastic_det _))

theorem voi_chooser_nonneg (φ : ℝ → ℝ) (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) :
    0 ≤ voi π (fun a θ => φ (u a θ)) P :=
  voi_nonneg π _ P

theorem voi_pos {π : Θ → ℝ} {u : A → Θ → ℝ} {P : Θ → X → ℝ} {x₁ x₂ : X}
    (hno : ∀ a, Speech.gain π u P a x₁ < Speech.best π u P x₁ ∨ Speech.gain π u P a x₂ < Speech.best π u P x₂) :
    0 < voi π u P :=
  sub_pos.2 (Speech.blackwell_strict (Speech.stochastic_det _) (y := ()) (by simp [Speech.det])
    (by simp [Speech.det]) hno)

theorem voi_zero_of_common_best {π : Θ → ℝ} {u : A → Θ → ℝ} {P : Θ → X → ℝ} (a₀ : A)
    (h : ∀ x a, Speech.gain π u P a x ≤ Speech.gain π u P a₀ x) : voi π u P = 0 := by
  have hb : ∀ x, Speech.best π u P x = Speech.gain π u P a₀ x := fun x =>
    le_antisymm (by unfold Speech.best; exact Finset.sup'_le _ _ fun a _ => h x a) (Speech.gain_le_best a₀ x)
  have hge : Speech.value π u P ≤ Speech.value π u (noInfo P) := by
    calc Speech.value π u P = ∑ x, Speech.gain π u P a₀ x := by
          unfold Speech.value
          exact Finset.sum_congr rfl fun x _ => hb x
      _ = Speech.gain π u (noInfo P) a₀ () := by
          rw [noInfo, Speech.gain_garble]
          simp [Speech.det]
      _ ≤ Speech.best π u (noInfo P) () := Speech.gain_le_best a₀ ()
      _ = Speech.value π u (noInfo P) := by simp [Speech.value]
  have hle := voi_nonneg π u P
  unfold voi at *
  linarith

theorem eia_worth_iff (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) (k : ℝ) :
    Speech.value π u (noInfo P) ≤ Speech.value π u P - k ↔ k ≤ voi π u P := by
  unfold voi
  constructor <;> intro hx <;> linarith

end EIA

section Deposit

abbrev Proper (c t τ d : ℝ) : Prop := c + t ≤ τ + d

noncomputable def choice (c t τ d : ℝ) : Bool := decide (Proper c t τ d)

noncomputable def socialCost (c h : ℝ) (proper : Bool) : ℝ := if proper then c else h

theorem charge_invites_dumping {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) : choice c t 0 0 = false := by
  unfold choice Proper
  simp only [decide_eq_false_iff_not, not_le]
  linarith

theorem deposit_eq_pigou (c d : ℝ) : choice c 0 0 d = choice c 0 d 0 := by
  unfold choice Proper
  simp

theorem deposit_cost (c h : ℝ) : socialCost c h (choice c 0 0 h) = min c h := by
  unfold socialCost choice Proper
  by_cases hch : c ≤ h
  · simp [hch]
  · simp [hch, min_eq_right (not_le.1 hch).le]

theorem charge_cost {c t : ℝ} (h : ℝ) (hc : 0 < c) (ht : 0 ≤ t) : socialCost c h (choice c t 0 0) = h := by
  rw [charge_invites_dumping hc ht]
  rfl

end Deposit

namespace Models

open Worlds.Gen3 (world B3 upto_univ econS econS_badMinority econS_value allocC allocC_transfers)

noncomputable def wK (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![1 / 2, 5, 0] b else ![1, 3, 0] b

noncomputable abbrev khC : Contract world := econS Bool Set.univ wK

theorem kh_regressive : Regressive khC true false 1 := by
  intro s b
  fin_cases b <;> norm_num [Sorted, wK]

theorem kh_netGain {T : ℕ} (hT : 1 ≤ T) : 0 < netGain khC true false T := by
  rw [← value_id_sub, econS_value hT, econS_value hT]
  norm_num [Fin.sum_univ_three, wK]

theorem kaldorHicks_split : khC.Justified false ∧ khC.Justified true ∧ BadMinority khC := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, econS_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · exact not_superior_of_regressive kh_regressive ⟨0, 0, by norm_num [wK]⟩
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wK]
    · exact superior_irrefl _

noncomputable def wD (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![2, 3 / 2, 0] b else ![3, 0, 0] b

noncomputable abbrev discC : Contract world := econS Bool Set.univ wD

theorem disc_separated (b : B3) : Courts.Separated discC 2 false true b := by
  fin_cases b
  · exact Or.inr (Or.inr (Or.inl fun s => by norm_num [wD]))
  · exact Or.inr (Or.inl fun s => by norm_num [wD])
  · exact Or.inl fun s => by norm_num [wD]

theorem discounting_rejected {δ : ℝ} (hδ : δ < 2 / 3) :
    δ * (3 / 2) - 1 < 0 ∧ discC.Superior true false ∧ ¬ discC.Justified false ∧ BadMinority discC := by
  have hsup : discC.Superior true false :=
    Courts.superior_of_separated disc_separated (Filter.eventually_atTop.2 ⟨1, fun T hT => by
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wD]⟩)
  exact ⟨by linarith, hsup, fun h => h.2 true (Set.mem_univ _) hsup, econS_badMinority⟩

noncomputable def vq : Fin 2 → ℝ := ![0, 19 / 5]

theorem qov_reverses :
    lot (univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) id (fun s => 1 + vq s) < lot (univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) id (fun _ => 3) ∧
      lot (univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) id (fun _ => 1 + 1) < lot (univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) id (fun _ => 3) ∧
      lot (univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) id (fun _ => 3) <
        lot (univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) id (fun s => 1 + max 1 (vq s)) ∧
      ∑ s, (1 / 2 : ℝ) * max 1 (vq s) - max 1 (∑ s, (1 / 2 : ℝ) * vq s) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [lot, Fin.sum_univ_two, vq, max_def]

theorem qov_cautious :
    lot (univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) (fun x => min x 3) (fun s => 1 + max 1 (vq s)) <
      lot (univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) (fun x => min x 3) (fun _ => 3) := by
  norm_num [lot, Fin.sum_univ_two, vq, max_def, min_def]

noncomputable def lL : Fin 3 → B3 → ℝ := fun _ => ![0, -2, 0]

noncomputable def lR : Fin 3 → B3 → ℝ := fun _ => ![-3 / 2, 0, 0]

theorem regulation_consistent :
    ¬ Deters 1 (1 / 2) 1 1 4 ∧ (1 : ℝ) ≤ 1 / 2 * 4 ∧
      costReg 1 0 4 (1 / 2) < costLiab 1 (1 / 2) 0 4 0 (liabCare 1 (1 / 2) 1 1 4) ∧
      ¬ (allocC fun _ => -3 / 2).Justified lL ∧ BadMinority (allocC fun _ => -3 / 2) := by
  have hD : ¬ Deters 1 (1 / 2) 1 1 4 := by norm_num [Deters, liabPerHarm]
  refine ⟨hD, by norm_num, ?_, ?_, econS_badMinority⟩
  · rw [shavell]
    left
    exact ⟨hD, by norm_num⟩
  · have : Nonempty (allocC fun _ => -3 / 2).State := ⟨(0 : Fin 3)⟩
    refine costlier_not_justified (G := {0, 1}) (l' := lR) (κ := fun _ => 0) (x := 2) (y := 3 / 2)
      (allocC_transfers _) (fun s => ⟨by norm_num [lR], by norm_num [lR]⟩) (fun s b hb => ?_) (fun s => ?_)
      (fun s => ?_) (by norm_num)
    · fin_cases b <;> simp_all [lL, lR]
    · simp [Contract.total, lL]
    · norm_num [Contract.total, lR]

noncomputable def lC : Fin 3 → B3 → ℝ := fun _ => ![-1, 0, 0]

theorem liability_needed :
    Deters 1 (1 / 2) 1 4 4 ∧ ¬ costReg 1 0 4 (1 / 2) < costLiab 1 (1 / 2) 0 4 0 (liabCare 1 (1 / 2) 1 4 4) ∧
      ¬ (allocC fun _ => -1).Justified lR ∧ BadMinority (allocC fun _ => -1) := by
  have hD : Deters 1 (1 / 2) 1 4 4 := by norm_num [Deters, liabPerHarm]
  refine ⟨hD, ?_, ?_, econS_badMinority⟩
  · rw [shavell]
    rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · exact h1 hD
    · norm_num at h2
  · have : Nonempty (allocC fun _ => -1).State := ⟨(0 : Fin 3)⟩
    refine costlier_not_justified (G := {0, 1}) (l' := lC) (κ := fun _ => 0) (x := 3 / 2) (y := 1)
      (allocC_transfers _) (fun s => ⟨by norm_num [lC], by norm_num [lC]⟩) (fun s b hb => ?_) (fun s => ?_)
      (fun s => ?_) (by norm_num)
    · fin_cases b <;> simp_all [lR, lC]
    · norm_num [Contract.total, lR]
    · norm_num [Contract.total, lC]

noncomputable def θv : Fin 3 → ℝ := ![-1, 0, 1]

noncomputable def wQ : Fin 3 → B3 → ℝ := fun s b => if b = 0 then wz 3 1 1 2 (θv s) (qStar 3 1 1 2) else 0

noncomputable def wP : Fin 3 → B3 → ℝ :=
  fun s b => if b = 0 then wz 3 1 1 2 (θv s) (qPrice 3 1 1 2 (θv s)) else 0

theorem weitzman_consistent :
    ¬ (allocC fun s => wz 3 1 1 2 (θv s) (qPrice 3 1 1 2 (θv s))).Justified wQ ∧
      BadMinority (allocC fun s => wz 3 1 1 2 (θv s) (qPrice 3 1 1 2 (θv s))) := by
  refine ⟨?_, econS_badMinority⟩
  refine quota_not_justified (G := {0, 1}) (lP := wP) (κ := fun _ => 0) (θ := θv) (b₀ := 3) (β := 1) (c₀ := 1)
    (γ := 2) (allocC_transfers _) (fun s => ⟨by simp [wP], by simp [wP]⟩) (by norm_num) (by norm_num) (by norm_num)
    (fun s b hb => ?_) (fun s => ?_) (fun s => ?_) ⟨0, by norm_num [θv]⟩
  · fin_cases b <;> simp_all [wQ, wP]
  · simp [Contract.total, wQ]
  · simp [Contract.total, wP]

noncomputable def wSq : Bool → Fin 3 → ℝ
  | true, s => wz 3 2 1 1 (θv s) (qPrice 3 2 1 1 (θv s))
  | false, s => wz 3 2 1 1 (θv s) (qStar 3 2 1 1)

noncomputable def wS (l : Bool) (s : Fin 3) (b : B3) : ℝ := if b = 0 then wSq l s else 0

theorem slope_needed :
    (econS Bool Set.univ wS).Justified false ∧ ¬ (econS Bool Set.univ wS).Justified true ∧
      BadMinority (econS Bool Set.univ wS) := by
  have hle : ∀ s b, wS true s b ≤ wS false s b := by
    intro s b
    by_cases hb : b = 0
    · simp only [wS, hb, ite_true]
      exact quota_ge (b₀ := 3) (β := 2) (c₀ := 1) (γ := 1) (by norm_num) (by norm_num) (θv s)
    · simp [wS, hb]
  have hlt : wS true 0 0 < wS false 0 0 := by
    norm_num [wS, wSq, θv, wz, qPrice, qStar]
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, fun h => ?_, econS_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · exact not_superior_of_le fun s b => hle s b
  · exact not_justified_of_better (C := econS Bool Set.univ wS) (Set.mem_univ false) (fun s b => hle s b)
      ⟨(0 : Fin 3), (0 : B3), hlt⟩ h

theorem hybrid_model (s : Fin 3) :
    wz 3 1 1 1 (θv s) (qStar 3 1 1 1) ≤ wz 3 1 1 1 (θv s) (qHybrid 3 1 1 1 (1 / 2) (θv s)) ∧
      wz 3 1 1 1 (θv s) (qPrice 3 1 1 1 (θv s)) ≤ wz 3 1 1 1 (θv s) (qHybrid 3 1 1 1 (1 / 2) (θv s)) ∧
      (θv s ≠ 0 → wz 3 1 1 1 (θv s) (qStar 3 1 1 1) < wz 3 1 1 1 (θv s) (qHybrid 3 1 1 1 (1 / 2) (θv s)) ∧
        wz 3 1 1 1 (θv s) (qPrice 3 1 1 1 (θv s)) < wz 3 1 1 1 (θv s) (qHybrid 3 1 1 1 (1 / 2) (θv s))) ∧
      qHybrid 3 1 1 1 (1 / 2) (θv s) = firstBest 3 1 1 1 (θv s) := by
  fin_cases s <;> norm_num [wz, qStar, qPrice, qHybrid, firstBest, θv]

noncomputable def wCm (l : Bool) (_ : Fin 3) (_ : B3) : ℝ :=
  if l then commonsW 3 2 (1 / 2) (2 - (((3 : ℕ) : ℝ) - 1) * (1 / 2)) else commonsW 3 2 (1 / 2) (2 - 0)

theorem commons_consistent : ¬ (econS Bool Set.univ wCm).Justified false ∧ BadMinority (econS Bool Set.univ wCm) := by
  have : Nonempty (econS Bool Set.univ wCm).State := ⟨(0 : Fin 3)⟩
  refine ⟨charge_not_justified (G := Finset.univ) (n := 3) (a := 2) (h := 1 / 2) (t := 0) (lC := true)
    (Set.mem_univ _) (by norm_num) (Finset.mem_univ (0 : B3)) (fun s b _ => ?_) (fun s b _ => ?_)
    (fun s b hb => absurd (Finset.mem_univ b) hb), econS_badMinority⟩
  · simp [wCm]
  · simp [wCm]

noncomputable def PE (θ x : Bool) : ℝ := if θ = x then 1 else 0

noncomputable def uE (a θ : Bool) : ℝ := if a = θ then 1 else 0

theorem eia_consistent : 0 < voi (fun _ : Bool => (1 / 2 : ℝ)) uE PE := by
  refine voi_pos (x₁ := true) (x₂ := false) fun a => ?_
  cases a
  · left
    exact lt_of_lt_of_le (by norm_num [Speech.gain, uE, PE, Fintype.sum_bool]) (Speech.gain_le_best true true)
  · right
    exact lt_of_lt_of_le (by norm_num [Speech.gain, uE, PE, Fintype.sum_bool]) (Speech.gain_le_best false false)

theorem eia_needed : voi (fun _ : Bool => (1 / 2 : ℝ)) (fun (_ _ : Bool) => (0 : ℝ)) PE = 0 :=
  voi_zero_of_common_best true fun x a => by simp [Speech.gain]

theorem deposit_consistent :
    choice 1 0 0 3 = true ∧ choice 1 (1 / 2) 0 0 = false ∧ socialCost 1 3 (choice 1 0 0 3) = 1 ∧
      socialCost 1 3 (choice 1 (1 / 2) 0 0) = 3 := by
  refine ⟨by norm_num [choice, Proper], charge_invites_dumping (by norm_num) (by norm_num), ?_,
    charge_cost 3 (by norm_num) (by norm_num)⟩
  rw [deposit_cost]
  norm_num

@[deprecated (since := "2026-12-11")] alias econS := Worlds.Gen3.econS
@[deprecated (since := "2026-12-11")] alias econS_badMinority := Worlds.Gen3.econS_badMinority
@[deprecated (since := "2026-12-11")] alias econS_value := Worlds.Gen3.econS_value
@[deprecated (since := "2026-12-11")] alias gen_one := Worlds.Gen3.gen_one
@[deprecated (since := "2026-12-11")] alias allocC := Worlds.Gen3.allocC
@[deprecated (since := "2026-12-11")] alias allocC_transfers := Worlds.Gen3.allocC_transfers

end Models

@[deprecated (since := "2026-12-11")] alias not_superior_of_regressive := Contract.not_superior_of_regressive
@[deprecated (since := "2026-12-11")] alias value_sub_eq := Contract.value_sub_eq
@[deprecated (since := "2026-12-11")] alias distWeight := Contract.distWeight
@[deprecated (since := "2026-12-11")] alias distWeight_nonneg := Contract.distWeight_nonneg
@[deprecated (since := "2026-12-11")] alias distWeight_spec := Contract.distWeight_spec
@[deprecated (since := "2026-12-11")] alias distWeight_antitone := Contract.distWeight_antitone
@[deprecated (since := "2026-12-11")] alias distWeight_id := Contract.distWeight_id
@[deprecated (since := "2026-12-11")] alias qov_nonneg := Lex.qov_nonneg
@[deprecated (since := "2026-12-11")] alias qov_zero_of_const := Lex.qov_zero_of_const
@[deprecated (since := "2026-12-11")] alias flexible_ge := Lex.flexible_ge
@[deprecated (since := "2026-12-11")] alias henry_bias := Lex.henry_bias

end Lex.CostBenefit

namespace Lex.CostBenefit

@[deprecated (since := "2026-12-11")] alias costlier_not_justified := Contract.costlier_not_justified

theorem misprice_loss (a m p : ℝ) :
    userW a m (a - m) - userW a m (a - p) = (p - m) ^ 2 / 2 := by
  unfold userW
  ring

theorem misprice_loss_pos {m p : ℝ} (h : p ≠ m) : 0 < (p - m) ^ 2 / 2 := by
  have hne : p - m ≠ 0 := sub_ne_zero.2 h
  exact div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))) two_pos

end Lex.CostBenefit
