import Lex.PropertyII
import Lex.DoubleDistortion
import Lex.SharesGain

open Finset

namespace Lex.Resources

open Contract

section Tools

variable {W : World} {C : Contract W}

end Tools

section Pricing

theorem price_takes (a p x : ℝ) : CostBenefit.userW a p x ≤ CostBenefit.userW a p (a - p) :=
  CostBenefit.user_best_response a p x

end Pricing

section WaterMarkets

variable {ι : Type*}

noncomputable def wv (a x : ℝ) : ℝ := a * x - x ^ 2 / 2

theorem water_identity {s : Finset ι} {a x xs : ι → ℝ} {μ : ℝ} (hμ : ∀ i ∈ s, a i - xs i = μ)
    (hsum : ∑ i ∈ s, x i = ∑ i ∈ s, xs i) :
    ∑ i ∈ s, wv (a i) (xs i) - ∑ i ∈ s, wv (a i) (x i) = ∑ i ∈ s, (x i - xs i) ^ 2 / 2 := by
  have h : ∀ i ∈ s, wv (a i) (xs i) - wv (a i) (x i) = μ * (xs i - x i) + (x i - xs i) ^ 2 / 2 := by
    intro i hi
    have ha : a i = μ + xs i := by linarith [hμ i hi]
    unfold wv
    rw [ha]
    ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hsum, sub_self, mul_zero, zero_add]

theorem water_market_ge {s : Finset ι} {a x xs : ι → ℝ} {μ : ℝ} (hμ : ∀ i ∈ s, a i - xs i = μ)
    (hsum : ∑ i ∈ s, x i = ∑ i ∈ s, xs i) : ∑ i ∈ s, wv (a i) (x i) ≤ ∑ i ∈ s, wv (a i) (xs i) := by
  have e := water_identity hμ hsum
  have : 0 ≤ ∑ i ∈ s, (x i - xs i) ^ 2 / 2 := Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem water_market_strict {s : Finset ι} {a x xs : ι → ℝ} {μ : ℝ} (hμ : ∀ i ∈ s, a i - xs i = μ)
    (hsum : ∑ i ∈ s, x i = ∑ i ∈ s, xs i) (hne : ∃ i ∈ s, x i ≠ xs i) :
    ∑ i ∈ s, wv (a i) (x i) < ∑ i ∈ s, wv (a i) (xs i) := by
  have e := water_identity hμ hsum
  have hpos : 0 < ∑ i ∈ s, (x i - xs i) ^ 2 / 2 := by
    refine Finset.sum_pos' (fun i _ => by positivity) ?_
    obtain ⟨i, hi, hx⟩ := hne
    exact ⟨i, hi, CostBenefit.misprice_loss_pos hx⟩
  linarith

theorem market_allocation_efficient {s : Finset ι} {a x : ι → ℝ} {p : ℝ}
    (hsum : ∑ i ∈ s, x i = ∑ i ∈ s, (a i - p)) :
    ∑ i ∈ s, wv (a i) (x i) ≤ ∑ i ∈ s, wv (a i) (a i - p) :=
  water_market_ge (μ := p) (fun i _ => by ring) hsum

theorem equal_values_equal_shares {s : Finset ι} {a x : ι → ℝ} {α c : ℝ} (ha : ∀ i ∈ s, a i = α)
    (hsum : ∑ i ∈ s, x i = ∑ _i ∈ s, c) : ∑ i ∈ s, wv (a i) (x i) ≤ ∑ i ∈ s, wv (a i) c :=
  water_market_ge (xs := fun _ => c) (μ := α - c) (fun i hi => by rw [ha i hi]) hsum

theorem riparian_example : wv 3 1 + wv 1 1 + 1 = wv 3 2 + wv 1 0 := by
  norm_num [wv]

end WaterMarkets

section Appropriation

variable {W : World} {C : Contract W}

theorem appropriation_race_not_justified [Nonempty C.State] {G : Finset W.Being} {lr : C.Law}
    {base : W.Being → ℝ} {V : ℝ} {c : ℝ → ℝ} {win : C.State → W.Being} {t : C.State → ℝ}
    {e : C.State → W.Being → ℝ} (hR : Space.Race C G lr base V c win t e) {la : C.Law} (hla : la ∈ C.feasible)
    (hgain : ∀ s b, b ∈ G → base b < C.welfare la s b)
    (hout : ∀ s b, b ∉ G → C.welfare lr s b ≤ C.welfare la s b) : ¬ C.Justified lr :=
  hR.not_justified hla hgain hout

end Appropriation

section ReturnFlows

noncomputable def transferOutcome (vb vs h t : ℝ) : ℝ := if t ≤ vb - vs then vb - vs - h else 0

theorem harm_charge_best (vb vs h t : ℝ) : transferOutcome vb vs h t ≤ transferOutcome vb vs h h := by
  unfold transferOutcome
  split_ifs <;> linarith

theorem freeTrade_strict {vb vs h : ℝ} (h0 : 0 ≤ vb - vs) (hh : vb - vs < h) :
    transferOutcome vb vs h 0 < transferOutcome vb vs h h := by
  unfold transferOutcome
  rw [ite_eq_left h0, ite_eq_right (not_le.2 hh)]
  linarith

noncomputable def noInjuryOutcome (vb vs h : ℝ) : ℝ := if 0 < h then 0 else transferOutcome vb vs h 0

theorem noInjury_le (vb vs h : ℝ) : noInjuryOutcome vb vs h ≤ transferOutcome vb vs h h := by
  unfold noInjuryOutcome
  split_ifs with hp
  · unfold transferOutcome
    split_ifs <;> linarith
  · exact harm_charge_best vb vs h 0

theorem noInjury_strict {vb vs h : ℝ} (hh0 : 0 < h) (hh : h < vb - vs) :
    noInjuryOutcome vb vs h < transferOutcome vb vs h h := by
  unfold noInjuryOutcome transferOutcome
  rw [ite_eq_left hh0, ite_eq_left hh.le]
  linarith

theorem free_trade_of_no_harm {vb vs h : ℝ} (hh : h = 0) :
    transferOutcome vb vs h 0 = transferOutcome vb vs h h := by
  subst hh
  rfl

end ReturnFlows

section ReturnFlowVeil

variable {W : World} {C : Contract W}

theorem transferRule_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ}
    {lX lH : C.Law} {gX gH : ℝ} (hS : Contract.SharesGain C G lX lH)
    (hX : ∀ s, Contract.total C G lX s = κ s + gX) (hHt : ∀ s, Contract.total C G lH s = κ s + gH)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lH s b) (hg : gX < gH) : ¬ C.Justified lX :=
  hS.not_justified_of_surplus hX hHt hout hg

theorem transferRule_not_justified [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lX lH : C.Law}
    {gX gH : ℝ} (hT : Transfers C G) (hH : lH ∈ C.feasible) (hX : ∀ s, total C G lX s = κ s + gX)
    (hHt : ∀ s, total C G lH s = κ s + gH) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lH s b)
    (hg : gX < gH) : ¬ C.Justified lX :=
  transferRule_not_justified_of_sharesGain (hT.sharesGain hH (Contract.Surplus.toWaste hX hHt hout hg).le) hX hHt hout
    hg

theorem pumping_charge_not_justified [Nonempty C.State] {G : Finset W.Being} {lO lC : C.Law} {n : ℕ} {a h t : ℝ}
    (hC : lC ∈ C.feasible) (ht : t ≠ ((n : ℝ) - 1) * h) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hO : ∀ s b, b ∈ G → C.welfare lO s b = CostBenefit.commonsW n a h (a - t))
    (hCw : ∀ s b, b ∈ G → C.welfare lC s b = CostBenefit.commonsW n a h (a - ((n : ℝ) - 1) * h))
    (hout : ∀ s b, b ∉ G → C.welfare lO s b ≤ C.welfare lC s b) : ¬ C.Justified lO :=
  CostBenefit.charge_not_justified hC ht hb₀ hO hCw hout

end ReturnFlowVeil

section FreeWater

theorem cash_beats_free (a p : ℝ) :
    CostBenefit.userW a p (a - p) + p * a = CostBenefit.userW a 0 a + p ^ 2 / 2 := by
  unfold CostBenefit.userW
  ring

noncomputable def blockW (a p q0 x : ℝ) : ℝ := a * x - x ^ 2 / 2 - p * max (x - q0) 0

theorem freeBlock_payoff {a p q0 x : ℝ} (hx : q0 ≤ x) :
    blockW a p q0 x = CostBenefit.userW a p x + p * q0 := by
  unfold blockW CostBenefit.userW
  rw [max_eq_left (by linarith)]
  ring

theorem freeBlock_best {a p q0 : ℝ} (hp : 0 ≤ p) (hq : q0 ≤ a - p) (x : ℝ) :
    blockW a p q0 x ≤ blockW a p q0 (a - p) := by
  rw [freeBlock_payoff hq]
  rcases le_total q0 x with hx | hx
  · rw [freeBlock_payoff hx]
    linarith [price_takes a p x]
  · unfold blockW CostBenefit.userW
    rw [max_eq_right (by linarith)]
    have h1 : (a - q0) * (a - q0) ≤ (a - x) * (a - x) :=
      mul_self_le_mul_self (by linarith) (by linarith)
    nlinarith [sq_nonneg (a - q0 - p), hp]

noncomputable def brakeW (a p p1 q0 x : ℝ) : ℝ := a * x - x ^ 2 / 2 - p1 * min x q0 - p * max (x - q0) 0

theorem priceBrake_payoff {a p p1 q0 x : ℝ} (hx : q0 ≤ x) :
    brakeW a p p1 q0 x = CostBenefit.userW a p x + (p - p1) * q0 := by
  unfold brakeW CostBenefit.userW
  rw [min_eq_right hx, max_eq_left (by linarith)]
  ring

theorem priceBrake_best {a p p1 q0 : ℝ} (hp1 : p1 ≤ p) (hq : q0 ≤ a - p) (x : ℝ) :
    brakeW a p p1 q0 x ≤ brakeW a p p1 q0 (a - p) := by
  rw [priceBrake_payoff hq]
  rcases le_total q0 x with hx | hx
  · rw [priceBrake_payoff hx]
    linarith [price_takes a p x]
  · unfold brakeW CostBenefit.userW
    rw [min_eq_left hx, max_eq_right (by linarith)]
    have h1 : (a - p1 - q0) * (a - p1 - q0) ≤ (a - p1 - x) * (a - p1 - x) :=
      mul_self_le_mul_self (by linarith) (by linarith)
    nlinarith [sq_nonneg (a - q0 - p), sq_nonneg (p - p1)]
end FreeWater

section FreeWaterVeil

variable {W : World} {C : Contract W}

theorem freeWater_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ}
    {lF lC : C.Law} {N p : ℝ} (hN : 0 < N) (hp : p ≠ 0) (hS : Contract.SharesGain C G lF lC)
    (hF : ∀ s, Contract.total C G lF s = κ s + -(N * (p ^ 2 / 2))) (hCt : ∀ s, Contract.total C G lC s = κ s + 0)
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lC s b) : ¬ C.Justified lF := by
  refine hS.not_justified_of_surplus hF hCt hout ?_
  have := CostBenefit.misprice_loss_pos (m := 0) hp
  simp only [sub_zero] at this
  have := mul_pos hN this
  linarith

theorem freeWater_not_justified [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lF lC : C.Law}
    {N p : ℝ} (hN : 0 < N) (hp : p ≠ 0) (hT : Transfers C G) (hC : lC ∈ C.feasible)
    (hF : ∀ s, total C G lF s = κ s + -(N * (p ^ 2 / 2))) (hCt : ∀ s, total C G lC s = κ s + 0)
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lC s b) : ¬ C.Justified lF := by
  have := CostBenefit.misprice_loss_pos (m := 0) hp
  simp only [sub_zero] at this
  have := mul_pos hN this
  exact freeWater_not_justified_of_sharesGain hN hp
    (hT.sharesGain hC (Contract.Surplus.toWaste hF hCt hout (by linarith)).le) hF hCt hout

end FreeWaterVeil

section Adequacy

def capReturn (pk P c k ρ : ℝ) : ℝ := pk * (P - c) + ρ - k

def capValue (pk v c k : ℝ) : ℝ := pk * (v - c) - k

theorem scarcity_aligns (pk v c k : ℝ) : capReturn pk v c k 0 = capValue pk v c k := by
  unfold capReturn capValue
  ring

theorem cap_return_eq (pk Pbar v c k : ℝ) :
    capReturn pk Pbar c k 0 = capValue pk v c k - pk * (v - Pbar) := by
  unfold capReturn capValue
  ring

theorem missing_money {pk Pbar v c : ℝ} (hpk : 0 < pk) (hcap : Pbar < v) :
    ∃ k, 0 < capValue pk v c k ∧ capReturn pk Pbar c k 0 < 0 := by
  have hd : 0 < pk * (v - Pbar) := mul_pos hpk (by linarith)
  refine ⟨pk * (v - c) - pk * (v - Pbar) / 2, ?_, ?_⟩
  · unfold capValue
    linarith
  · rw [cap_return_eq pk Pbar v c]
    unfold capValue
    linarith

theorem capacity_payment_restores (pk Pbar v c k : ℝ) :
    capReturn pk Pbar c k (pk * (v - Pbar)) = capValue pk v c k := by
  unfold capReturn capValue
  ring

theorem capacity_overpay {pk Pbar v c ρ : ℝ} (hρ : pk * (v - Pbar) < ρ) :
    ∃ k, capValue pk v c k < 0 ∧ 0 < capReturn pk Pbar c k ρ := by
  refine ⟨pk * (v - c) + (ρ - pk * (v - Pbar)) / 2, ?_, ?_⟩
  · unfold capValue
    linarith
  · unfold capReturn
    nlinarith

theorem commitment_gap (pk Pbar v c k q : ℝ) :
    capReturn pk (q * Pbar + (1 - q) * v) c k 0 = capValue pk v c k - q * pk * (v - Pbar) := by
  unfold capReturn capValue
  ring

theorem capacity_payment_under_commitment (pk Pbar v c k q : ℝ) :
    capReturn pk (q * Pbar + (1 - q) * v) c k (q * pk * (v - Pbar)) = capValue pk v c k := by
  unfold capReturn capValue
  ring

theorem no_gap_without_cap (pk Pbar v c k : ℝ) :
    capReturn pk (0 * Pbar + (1 - 0) * v) c k 0 = capValue pk v c k := by
  unfold capReturn capValue
  ring

end Adequacy

section AdequacyVeil

variable {W : World} {C : Contract W}

theorem missingMoney_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ}
    {lCap lS : C.Law} {Vm e : ℝ} (hSG : Contract.SharesGain C G lCap lS) (hCap : ∀ s, total C G lCap s = κ s + -Vm)
    (hSt : ∀ s, total C G lS s = κ s + -e) (hout : ∀ s b, b ∉ G → C.welfare lCap s b ≤ C.welfare lS s b)
    (he : e < Vm) : ¬ C.Justified lCap :=
  hSG.not_justified_of_surplus hCap hSt hout (by linarith)

theorem missingMoney_not_justified [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lCap lS : C.Law}
    {Vm e : ℝ} (hT : Transfers C G) (hS : lS ∈ C.feasible) (hCap : ∀ s, total C G lCap s = κ s + -Vm)
    (hSt : ∀ s, total C G lS s = κ s + -e) (hout : ∀ s b, b ∉ G → C.welfare lCap s b ≤ C.welfare lS s b)
    (he : e < Vm) : ¬ C.Justified lCap :=
  missingMoney_not_justified_of_sharesGain (hT.sharesGain hS (Contract.Surplus.toWaste hCap hSt hout (by linarith)).le)
    hCap hSt hout he

end AdequacyVeil

section NuclearLiability

theorem liabilityCap_underdeters {Δ A h : ℝ} (hΔ : 0 < Δ) (hA : A < h) :
    ∃ c, c ≤ Δ * h ∧ ¬ CostBenefit.Deters c Δ 1 A h := by
  refine ⟨Δ * ((A + h) / 2), by nlinarith, ?_⟩
  unfold CostBenefit.Deters CostBenefit.liabPerHarm
  rw [min_eq_right hA.le, one_mul, not_le]
  nlinarith

theorem fullLiability_deters_iff {c Δ A h : ℝ} (hA : h ≤ A) :
    CostBenefit.Deters c Δ 1 A h ↔ c ≤ Δ * h :=
  CostBenefit.deters_iff_of_full hA

end NuclearLiability

section Nodal

theorem zonal_misplaces {p lmp₁ lmp₂ e₁ e₂ : ℝ} (he : e₁ < e₂) (hs : lmp₁ - e₁ < lmp₂ - e₂) :
    p - e₂ < p - e₁ ∧ 0 < (lmp₂ - e₂) - (lmp₁ - e₁) := by
  constructor <;> linarith

theorem zonal_eq_nodal_of_uncongested {p lmp₁ lmp₂ e₁ e₂ : ℝ} (h : lmp₁ = lmp₂) :
    (p - e₁ ≤ p - e₂ ↔ lmp₁ - e₁ ≤ lmp₂ - e₂) := by
  subst h
  constructor <;> intro <;> linarith

theorem redispatch_cost (c₁ c₂ Q K : ℝ) : (c₁ * K + c₂ * (Q - K)) - c₁ * Q = (c₂ - c₁) * (Q - K) := by
  ring

theorem congestion_rent (lmp₁ lmp₂ K : ℝ) : lmp₂ * K - lmp₁ * K = (lmp₂ - lmp₁) * K := by
  ring
end Nodal

section NodalVeil

variable {W : World} {C : Contract W}

theorem zonal_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ}
    {lZ lN : C.Law} {Lz e : ℝ} (hS : Contract.SharesGain C G lZ lN)
    (hZ : ∀ s, Contract.total C G lZ s = κ s + -Lz) (hNt : ∀ s, Contract.total C G lN s = κ s + -e)
    (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lN s b) (he : e < Lz) : ¬ C.Justified lZ :=
  hS.not_justified_of_surplus hZ hNt hout (by linarith)

theorem zonal_not_justified [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lZ lN : C.Law} {Lz e : ℝ}
    (hT : Transfers C G) (hN : lN ∈ C.feasible) (hZ : ∀ s, total C G lZ s = κ s + -Lz)
    (hNt : ∀ s, total C G lN s = κ s + -e) (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lN s b)
    (he : e < Lz) : ¬ C.Justified lZ :=
  zonal_not_justified_of_sharesGain (hT.sharesGain hN (Contract.Surplus.toWaste hZ hNt hout (by linarith)).le) hZ hNt
    hout he

end NodalVeil

section Transmission

variable {J : Type*}

theorem beneficiary_pays {s : Finset J} {b : J → ℝ} {F : ℝ} (hb : ∀ j ∈ s, 0 ≤ b j)
    (hB : 0 < ∑ j ∈ s, b j) :
    (∀ j ∈ s, 0 ≤ b j - b j / (∑ k ∈ s, b k) * F) ↔ F ≤ ∑ j ∈ s, b j := by
  constructor
  · intro h
    have hsum := Finset.sum_nonneg h
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, div_self hB.ne', one_mul] at hsum
    linarith
  · intro h j hj
    have e : b j - b j / (∑ k ∈ s, b k) * F = b j * ((∑ k ∈ s, b k) - F) / (∑ k ∈ s, b k) := by
      field_simp
    rw [e]
    exact div_nonneg (mul_nonneg (hb j hj) (sub_nonneg.2 h)) hB.le

theorem postage_example :
    ((3 : ℝ) + 1 ≥ 3) ∧ ((1 : ℝ) < 3) ∧ ((1 : ℝ) - 3 / 2 < 0) ∧
      (0 < (3 : ℝ) - 3 / 4 * 3) ∧ (0 < (1 : ℝ) - 1 / 4 * 3) := by
  norm_num

end Transmission

section TransmissionVeil

variable {W : World} {C : Contract W}

theorem noLine_not_justified [Fintype J] [Nonempty C.State] {home : W.Being → J} {lN lL : C.Law}
    (hL : lL ∈ C.feasible) {b : J → ℝ} {F : ℝ} (hb : ∀ j, 0 ≤ b j) (hF : F < ∑ j, b j)
    (hw : ∀ s x, C.welfare lL s x = C.welfare lN s x + (b (home x) - b (home x) / (∑ j, b j) * F))
    {x₀ : W.Being} (hx₀ : 0 < b (home x₀)) : ¬ C.Justified lN := by
  have hB : 0 < ∑ j, b j := lt_of_lt_of_le hx₀ (Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ _))
  have hnet : ∀ j, b j - b j / (∑ k, b k) * F = b j * ((∑ k, b k) - F) / (∑ k, b k) := by
    intro j
    field_simp
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine not_justified_of_better hL (fun s x => ?_) ⟨s₀, x₀, ?_⟩
  · rw [hw, hnet]
    have : 0 ≤ b (home x) * ((∑ k, b k) - F) / (∑ k, b k) :=
      div_nonneg (mul_nonneg (hb _) (by linarith)) hB.le
    linarith
  · rw [hw, hnet]
    have : 0 < b (home x₀) * ((∑ k, b k) - F) / (∑ k, b k) :=
      div_pos (mul_pos hx₀ (by linarith)) hB
    linarith

end TransmissionVeil

section Support

theorem farmer_supply (P x : ℝ) : P * x - x ^ 2 / 2 ≤ P * P - P ^ 2 / 2 := by
  nlinarith [sq_nonneg (x - P)]

theorem support_net_loss (P p₀ : ℝ) : (P - p₀) * P - (P ^ 2 / 2 - p₀ ^ 2 / 2) = (P - p₀) ^ 2 / 2 := by
  ring

theorem quota_loss (a c Q : ℝ) :
    CostBenefit.userW a c (a - c) - CostBenefit.userW a c Q = (a - c - Q) ^ 2 / 2 := by
  unfold CostBenefit.userW
  ring

theorem quota_capitalized {r i : ℝ} (hr : 0 < r) (hi : 0 < i) : r / i - r / i = 0 ∧ 0 < r / i :=
  ⟨sub_self _, div_pos hr hi⟩

theorem premiumSubsidy_margin {σ : ℝ} (hσ : 0 < σ) : ∃ E k : ℝ, E - k < 0 ∧ 0 ≤ E - k + σ :=
  ⟨0, σ / 2, by linarith, by linarith⟩

theorem selfSufficiency_loss (a P p₀ : ℝ) :
    ((p₀ * p₀ - p₀ ^ 2 / 2) - (p₀ * P - P ^ 2 / 2)) +
        (CostBenefit.userW a p₀ (a - p₀) - CostBenefit.userW a p₀ (a - P)) = (P - p₀) ^ 2 := by
  unfold CostBenefit.userW
  ring

theorem areaPayment_to_landowner (ret r σ : ℝ) : (ret + σ) - (r + σ) = ret - r := by
  ring
end Support

section SupportVeil

variable {W : World} {C : Contract W}

theorem priceSupport_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ}
    {lS lD : C.Law} {N P p₀ : ℝ} (hN : 0 < N) (hP : P ≠ p₀) (hSG : Contract.SharesGain C G lS lD)
    (hS : ∀ s, Contract.total C G lS s = κ s + -(N * ((P - p₀) ^ 2 / 2)))
    (hDt : ∀ s, Contract.total C G lD s = κ s + 0)
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lD s b) : ¬ C.Justified lS := by
  refine hSG.not_justified_of_surplus hS hDt hout ?_
  have := mul_pos hN (CostBenefit.misprice_loss_pos hP)
  linarith

theorem priceSupport_not_justified [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lS lD : C.Law}
    {N P p₀ : ℝ} (hN : 0 < N) (hP : P ≠ p₀) (hT : Transfers C G) (hD : lD ∈ C.feasible)
    (hS : ∀ s, total C G lS s = κ s + -(N * ((P - p₀) ^ 2 / 2))) (hDt : ∀ s, total C G lD s = κ s + 0)
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lD s b) : ¬ C.Justified lS := by
  have := mul_pos hN (CostBenefit.misprice_loss_pos hP)
  exact priceSupport_not_justified_of_sharesGain hN hP
    (hT.sharesGain hD (Contract.Surplus.toWaste hS hDt hout (by linarith)).le) hS hDt hout

theorem needBased_superior [Nonempty C.State] [DecidableEq W.Being] {P L : Finset W.Being} (hdisj : Disjoint P L)
    (hP : P.Nonempty) (hL : L.Nonempty) {lF lN : C.Law} {w0 x R : ℝ} (hR : 0 < R)
    (hch : ∀ b ∈ P ∪ L, C.chance b = w0) (hp : ∀ s b, b ∈ P → C.welfare lF s b = x + R / P.card)
    (hl : ∀ s b, b ∈ L → C.welfare lF s b = x) (hn : ∀ s b, b ∈ P ∪ L → C.welfare lN s b = x + R / (P ∪ L).card)
    (hout : ∀ s b, b ∉ P ∪ L → C.welfare lF s b = C.welfare lN s b) : C.Superior lN lF :=
  Contract.superior_of_trust hdisj hP hL hR hch hp hl hn hout

end SupportVeil

section PublicLands

theorem openAuction_nonuse {v₁ v₂ : ℝ} (h : v₁ < v₂) :
    Space.vickrey v₂ v₂ v₁ = v₂ - v₁ ∧ Space.vickrey v₁ v₁ v₂ = 0 := by
  unfold Space.vickrey
  rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]
  exact ⟨rfl, rfl⟩

theorem royalty_strands {v c ρ : ℝ} (hv : c < v) (hvρ : v < c + ρ) : v - c - ρ < 0 ∧ 0 < v - c :=
  ⟨by linarith, by linarith⟩

variable {W : World} {C : Contract W}

theorem publicLandRent_in_trust [Nonempty C.State] [DecidableEq W.Being] {P L : Finset W.Being}
    (hdisj : Disjoint P L) (hP : P.Nonempty) (hL : L.Nonempty) {lp lt : C.Law} {w0 x R : ℝ} (hR : 0 < R)
    (hch : ∀ b ∈ P ∪ L, C.chance b = w0) (hp : ∀ s b, b ∈ P → C.welfare lp s b = x + R / P.card)
    (hl : ∀ s b, b ∈ L → C.welfare lp s b = x) (ht : ∀ s b, b ∈ P ∪ L → C.welfare lt s b = x + R / (P ∪ L).card)
    (hout : ∀ s b, b ∉ P ∪ L → C.welfare lp s b = C.welfare lt s b) : C.Superior lt lp :=
  Contract.superior_of_trust hdisj hP hL hR hch hp hl ht hout

end PublicLands

namespace Models

open Worlds.Gen3 (world B3 econS econS_value econS_badMinority allocC allocC_transfers)

noncomputable def lFree : Fin 3 → B3 → ℝ := fun _ => ![-1 / 2, 0, 0]

noncomputable def lCash : Fin 3 → B3 → ℝ := fun _ => ![0, 0, 0]

theorem freeWater_consistent : ¬ (allocC fun _ => 0).Justified lFree ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine freeWater_not_justified (G := {0, 1}) (κ := fun _ => 0) (lC := lCash) (N := 1) (p := 1)
    (by norm_num) (by norm_num) (allocC_transfers _) (fun s => ⟨by norm_num [lCash], by norm_num [lCash]⟩)
    (fun s => ?_) (fun s => ?_) (fun s b hb => ?_)
  · norm_num [Contract.total, lFree]
  · norm_num [Contract.total, lCash]
  · fin_cases b <;> simp_all [lFree, lCash]

noncomputable def lSupport : Fin 3 → B3 → ℝ := fun _ => ![0, -1 / 2, 0]

theorem support_consistent : ¬ (allocC fun _ => 0).Justified lSupport ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine priceSupport_not_justified (G := {0, 1}) (κ := fun _ => 0) (lD := lCash) (N := 1) (P := 1) (p₀ := 0)
    (by norm_num) (by norm_num) (allocC_transfers _) (fun s => ⟨by norm_num [lCash], by norm_num [lCash]⟩)
    (fun s => ?_) (fun s => ?_) (fun s b hb => ?_)
  · norm_num [Contract.total, lSupport]
  · norm_num [Contract.total, lCash]
  · fin_cases b <;> simp_all [lSupport, lCash]

noncomputable def lZonal : Fin 3 → B3 → ℝ := fun _ => ![-2, 0, 0]

noncomputable def lNodal : Fin 3 → B3 → ℝ := fun _ => ![-1, 0, 0]

theorem zonal_consistent : ¬ (allocC fun _ => 0).Justified lZonal ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine zonal_not_justified (G := {0, 1}) (κ := fun _ => 0) (lN := lNodal) (Lz := 2) (e := 1)
    (allocC_transfers _) (fun s => ⟨by norm_num [lNodal], by norm_num [lNodal]⟩) (fun s => ?_) (fun s => ?_)
    (fun s b hb => ?_) (by norm_num)
  · norm_num [Contract.total, lZonal]
  · norm_num [Contract.total, lNodal]
  · fin_cases b <;> simp_all [lZonal, lNodal]

noncomputable def lCapped : Fin 3 → B3 → ℝ := fun _ => ![0, -3, 0]

noncomputable def lScarce : Fin 3 → B3 → ℝ := fun _ => ![0, -1, 0]

theorem missingMoney_consistent : ¬ (allocC fun _ => 0).Justified lCapped ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine missingMoney_not_justified (G := {0, 1}) (κ := fun _ => 0) (lS := lScarce) (Vm := 3) (e := 1)
    (allocC_transfers _) (fun s => ⟨by norm_num [lScarce], by norm_num [lScarce]⟩) (fun s => ?_) (fun s => ?_)
    (fun s b hb => ?_) (by norm_num)
  · norm_num [Contract.total, lCapped]
  · norm_num [Contract.total, lScarce]
  · fin_cases b <;> simp_all [lCapped, lScarce]

noncomputable def wSup (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![0, 0, 5] b else ![1, 0, 3] b

noncomputable abbrev supC : Contract world := econS Bool Set.univ wSup

theorem sup_regressive : Regressive supC true false 1 := by
  intro s b
  fin_cases b <;> norm_num [Sorted, wSup]

theorem support_needs_transfers :
    (∑ b : B3, wSup false 0 b < ∑ b : B3, wSup true 0 b) ∧ supC.Justified false ∧ supC.Justified true ∧
      BadMinority supC := by
  refine ⟨by norm_num [Fin.sum_univ_three, wSup], ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, econS_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · exact Contract.not_superior_of_regressive sup_regressive ⟨0, 0, by norm_num [wSup]⟩
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wSup]
    · exact superior_irrefl _

end Models

@[deprecated (since := "2026-12-11")] alias lower_surplus_rejected := Contract.Transfers.not_justified_of_surplus
@[deprecated (since := "2026-12-11")] alias misprice_loss := CostBenefit.misprice_loss
@[deprecated (since := "2026-12-11")] alias misprice_loss_pos := CostBenefit.misprice_loss_pos

end Lex.Resources
