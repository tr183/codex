import Lex.BequestJoint
import Lex.SharesGain

open Finset Filter Topology

namespace Lex.BequestFinite

open BenchmarkGapsII (bq famTot tauStar)
open BequestJoint (heirW giverW tauU)

section Grant

noncomputable def payoff (β k τ c : ℝ) (g : ℝ → ℝ) (b : ℝ) : ℝ := β * (c + (1 - τ) * b + g b) - b ^ 2 / (2 * k)

theorem fixed_grant_best {β k τ c : ℝ} (hk : 0 < k) (g₀ b : ℝ) :
    payoff β k τ c (fun _ => g₀) b ≤ payoff β k τ c (fun _ => g₀) (bq β k τ) := by
  have h := BenchmarkGapsII.altruist_best (β := β) (τ := τ) hk b
  have e : ∀ x, payoff β k τ c (fun _ => g₀) x = β * c + β * g₀ + (β * (1 - τ) * x - x ^ 2 / (2 * k)) :=
    fun x => by unfold payoff; ring
  rw [e, e]
  linarith

theorem affine_best {β k τ c g₀ s : ℝ} (hk : 0 < k) (b : ℝ) :
    payoff β k τ c (fun x => g₀ + s * x) (β * k * (1 - τ + s)) - payoff β k τ c (fun x => g₀ + s * x) b =
      (b - β * k * (1 - τ + s)) ^ 2 / (2 * k) := by
  unfold payoff
  field_simp
  ring

theorem affine_priceTaking_iff {β k τ c g₀ s : ℝ} (hβ : 0 < β) (hk : 0 < k) :
    (∀ b, payoff β k τ c (fun x => g₀ + s * x) b ≤ payoff β k τ c (fun x => g₀ + s * x) (bq β k τ)) ↔ s = 0 := by
  constructor
  · intro h
    have e := affine_best (c := c) (g₀ := g₀) (s := s) (τ := τ) (β := β) hk (bq β k τ)
    have h1 := h (β * k * (1 - τ + s))
    have h2 : (bq β k τ - β * k * (1 - τ + s)) ^ 2 / (2 * k) ≤ 0 := by linarith
    have h3 : (bq β k τ - β * k * (1 - τ + s)) ^ 2 = 0 := by
      have : 0 ≤ (bq β k τ - β * k * (1 - τ + s)) ^ 2 / (2 * k) := by positivity
      have h4 : (bq β k τ - β * k * (1 - τ + s)) ^ 2 / (2 * k) = 0 := le_antisymm h2 this
      rcases div_eq_zero_iff.1 h4 with h5 | h5
      · exact h5
      · exfalso; linarith
    have h6 : β * k * s = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
      unfold bq at this
      linarith
    rcases mul_eq_zero.1 h6 with h7 | h7
    · exfalso; exact (mul_pos hβ hk).ne' h7
    · exact h7
  · rintro rfl b
    have e := affine_best (c := c) (g₀ := g₀) (s := 0) (τ := τ) (β := β) hk b
    have hb : β * k * (1 - τ + 0) = bq β k τ := by unfold bq; ring
    rw [hb] at e
    have : 0 ≤ (b - bq β k τ) ^ 2 / (2 * k) := by positivity
    linarith

theorem best_needs_flat_grant {β k τ c d : ℝ} {g : ℝ → ℝ} (hβ : β ≠ 0) (hk : 0 < k)
    (hg : HasDerivAt g d (bq β k τ)) (hmax : ∀ b, payoff β k τ c g b ≤ payoff β k τ c g (bq β k τ)) : d = 0 := by
  set a := bq β k τ with ha
  have hloc : IsLocalMax (payoff β k τ c g) a := Filter.Eventually.of_forall hmax
  have hd : HasDerivAt (payoff β k τ c g) (β * ((1 - τ) + d) - 2 * a / (2 * k)) a := by
    have h1 : HasDerivAt (fun b => β * (c + (1 - τ) * b + g b)) (β * ((1 - τ) + d)) a := by
      have := (((hasDerivAt_const a c).add ((hasDerivAt_id a).const_mul (1 - τ))).add hg).const_mul β
      convert this using 1
      · simp
      · ring
    have h2 : HasDerivAt (fun b : ℝ => b ^ 2 / (2 * k)) (2 * a / (2 * k)) a := by
      have := (hasDerivAt_pow 2 a).div_const (2 * k)
      convert this using 1
      simp
    exact h1.sub h2
  have h0 := hloc.hasDerivAt_eq_zero hd
  have hk' : k ≠ 0 := hk.ne'
  have : 2 * a / (2 * k) = β * (1 - τ) := by rw [ha]; unfold bq; field_simp
  rw [this] at h0
  have : β * d = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left hβ

end Grant

section Finite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def grantS (A b : ι → ℝ) (σ τ : ℝ) : ℝ := MarketFailures.avg (fun j => σ * A j + τ * b j)

noncomputable def heirS (A b : ι → ℝ) (σ τ : ℝ) (i : ι) : ℝ := (1 - σ) * A i + (1 - τ) * b i + grantS A b σ τ

noncomputable def giverS (A k b : ι → ℝ) (β σ τ : ℝ) (i : ι) : ℝ := β * heirS A b σ τ i - b i ^ 2 / (2 * k i)

noncomputable def bqN (β k τ N : ℝ) : ℝ := β * k * (1 - (1 - 1 / N) * τ)

theorem grantS_update (A b : ι → ℝ) (σ τ : ℝ) (i : ι) (x : ℝ) :
    grantS A (Function.update b i x) σ τ = grantS A b σ τ + τ * (x - b i) / Fintype.card ι := by
  unfold grantS MarketFailures.avg
  have h : ∑ j, (σ * A j + τ * Function.update b i x j) = ∑ j, (σ * A j + τ * b j) + τ * (x - b i) := by
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
    have : ∀ j, σ * A j + τ * Function.update b i x j - (σ * A j + τ * b j) =
        if j = i then τ * (x - b i) else 0 := fun j => by
      by_cases hj : j = i
      · subst hj; simp; ring
      · simp [hj]
    simp_rw [this]
    simp
  rw [h, add_div]

theorem best_gift {A k b : ι → ℝ} {β σ τ : ℝ} {i : ι} (hk : 0 < k i) (x : ℝ) :
    giverS A k (Function.update b i (bqN β (k i) τ (Fintype.card ι))) β σ τ i -
        giverS A k (Function.update b i x) β σ τ i =
      (x - bqN β (k i) τ (Fintype.card ι)) ^ 2 / (2 * k i) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by
    have : Nonempty ι := ⟨i⟩
    exact_mod_cast Fintype.card_ne_zero
  unfold giverS heirS
  simp only [Function.update_self, grantS_update]
  unfold bqN
  field_simp
  ring

theorem best_gift_unique {A k b : ι → ℝ} {β σ τ : ℝ} {i : ι} (hk : 0 < k i) {x : ℝ}
    (hx : x ≠ bqN β (k i) τ (Fintype.card ι)) :
    giverS A k (Function.update b i x) β σ τ i <
      giverS A k (Function.update b i (bqN β (k i) τ (Fintype.card ι))) β σ τ i := by
  have e := best_gift (A := A) (b := b) (β := β) (σ := σ) (τ := τ) hk x
  have : 0 < (x - bqN β (k i) τ (Fintype.card ι)) ^ 2 / (2 * k i) := by
    have : x - bqN β (k i) τ (Fintype.card ι) ≠ 0 := sub_ne_zero.2 hx
    positivity
  linarith

theorem bqN_sub_bq (β k τ N : ℝ) : bqN β k τ N - bq β k τ = β * k * τ / N := by
  unfold bqN bq; ring

theorem strat_priceTaking_iff {A k b : ι → ℝ} {β σ τ : ℝ} {i : ι} (hβ : 0 < β) (hk : 0 < k i) :
    (∀ x, giverS A k (Function.update b i x) β σ τ i ≤
        giverS A k (Function.update b i (bq β (k i) τ)) β σ τ i) ↔ τ = 0 := by
  have hN : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  constructor
  · intro h
    by_contra hτ
    have hne : bq β (k i) τ ≠ bqN β (k i) τ (Fintype.card ι) := by
      intro h0
      have e := bqN_sub_bq β (k i) τ (Fintype.card ι)
      rw [← h0, sub_self] at e
      have : β * k i * τ / Fintype.card ι ≠ 0 := by
        have := mul_ne_zero (mul_pos hβ hk).ne' hτ
        exact div_ne_zero this hN.ne'
      exact this e.symm
    have := best_gift_unique (A := A) (b := b) (σ := σ) hk hne
    linarith [h (bqN β (k i) τ (Fintype.card ι))]
  · rintro rfl x
    have e : bq β (k i) 0 = bqN β (k i) 0 (Fintype.card ι) := by unfold bq bqN; ring
    rw [e]
    have := best_gift (A := A) (b := b) (σ := σ) (τ := 0) (β := β) hk x
    have : 0 ≤ (x - bqN β (k i) 0 (Fintype.card ι)) ^ 2 / (2 * k i) := by positivity
    linarith

theorem bqN_tendsto (β k τ : ℝ) : Tendsto (fun N : ℕ => bqN β k τ N) atTop (𝓝 (bq β k τ)) := by
  have h : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).sub h |>.mul_const τ))
    |>.const_mul (β * k)
  have e : bq β k τ = β * k * (1 - (1 - 0) * τ) := by unfold bq; ring
  rw [e]
  exact h2

theorem bqN_one (β k τ : ℝ) : bqN β k τ 1 = β * k := by unfold bqN; ring

theorem review_deviation (σ : ℝ) :
    bqN 1 1 (1 / 2) 2 = 3 / 4 ∧ bq 1 1 (1 / 2) = 1 / 2 ∧
      giverS (fun _ : Fin 2 => 0) (fun _ => 1) (Function.update ![1 / 2, 1 / 2] 0 (3 / 4)) 1 σ (1 / 2) 0 -
        giverS (fun _ : Fin 2 => 0) (fun _ => 1) ![1 / 2, 1 / 2] 1 σ (1 / 2) 0 = 1 / 32 := by
  refine ⟨by norm_num [bqN], by norm_num [bq], ?_⟩
  have e := best_gift (A := fun _ : Fin 2 => 0) (k := fun _ => 1) (b := ![1 / 2, 1 / 2]) (β := 1) (σ := σ)
    (τ := 1 / 2) (i := 0) one_pos (1 / 2)
  have h1 : Function.update (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 (1 / 2) = ![1 / 2, 1 / 2] := by
    rw [Function.update_eq_self_iff]; simp
  have h2 : bqN 1 ((fun _ : Fin 2 => (1 : ℝ)) 0) (1 / 2) (Fintype.card (Fin 2)) = 3 / 4 := by
    norm_num [bqN]
  rw [h1, h2] at e
  rw [e]
  norm_num

end Finite

section Equilibrium

noncomputable def heirE (θ A k Ab kb β σ τ : ℝ) : ℝ :=
  (1 - σ) * A + σ * Ab + β * (1 - θ * τ) * ((1 - τ) * k + τ * kb)

noncomputable def giverE (θ A k Ab kb β σ τ : ℝ) : ℝ :=
  β * heirE θ A k Ab kb β σ τ - β ^ 2 * (1 - θ * τ) ^ 2 * k / 2

theorem heirE_one (A k Ab kb β σ τ : ℝ) : heirE 1 A k Ab kb β σ τ = heirW A k Ab kb β σ τ := by
  rw [BequestJoint.heirW_eq]; unfold heirE; ring

theorem giverE_one {A k Ab kb β σ τ : ℝ} (hk : 0 ≤ k) : giverE 1 A k Ab kb β σ τ = giverW A k Ab kb β σ τ := by
  rw [BequestJoint.giverW_eq hk]; unfold giverE heirE; ring

theorem bqN_eq_bq (β k τ N : ℝ) : bqN β k τ N = bq β k ((1 - 1 / N) * τ) := by unfold bqN bq; ring

theorem heirE_sub (θ A k Ab kb β σ τ : ℝ) :
    heirE θ A k Ab kb β σ τ - heirW A k Ab kb β σ (θ * τ) = β * (1 - θ * τ) * ((θ - 1) * τ) * (k - kb) := by
  rw [BequestJoint.heirW_eq]; unfold heirE; ring

variable {ι : Type*} [Fintype ι]

noncomputable def eqGift (k : ι → ℝ) (β τ : ℝ) : ι → ℝ := fun j => bqN β (k j) τ (Fintype.card ι)

theorem heirS_eq [Nonempty ι] (A k : ι → ℝ) (β σ τ : ℝ) (i : ι) :
    heirS A (eqGift k β τ) σ τ i = heirE (1 - 1 / Fintype.card ι) (A i) (k i) (MarketFailures.avg A)
      (MarketFailures.avg k) β σ τ := by
  set m := 1 - (1 - 1 / (Fintype.card ι : ℝ)) * τ
  have hg : ∀ j, σ * A j + τ * eqGift k β τ j = σ * A j + (τ * β * m) * k j := fun j => by
    unfold eqGift bqN; ring
  unfold heirS grantS heirE
  simp_rw [hg]
  unfold MarketFailures.avg
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_div, mul_div_assoc, mul_div_assoc]
  unfold eqGift bqN
  ring

theorem giverS_eq [Nonempty ι] (A k : ι → ℝ) (hk : ∀ j, 0 ≤ k j) (β σ τ : ℝ) (i : ι) :
    giverS A k (eqGift k β τ) β σ τ i = giverE (1 - 1 / Fintype.card ι) (A i) (k i) (MarketFailures.avg A)
      (MarketFailures.avg k) β σ τ := by
  unfold giverS giverE
  rw [heirS_eq]
  congr 1
  unfold eqGift bqN
  rcases (hk i).eq_or_lt with h | h
  · rw [← h]; simp
  · field_simp

theorem budgetS [Nonempty ι] (A b : ι → ℝ) (σ τ : ℝ) : ∑ i, heirS A b σ τ i = ∑ i, (A i + b i) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold heirS grantS MarketFailures.avg
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  field_simp
  ring

theorem total_eq_strat [Nonempty ι] (A k : ι → ℝ) (β σ τ : ℝ) :
    ∑ i, (heirS A (eqGift k β τ) σ τ i + giverS A k (eqGift k β τ) β σ τ i) =
      ∑ i, famTot 1 1 β (k i) ((1 - 1 / Fintype.card ι) * τ) + (1 + β) * ∑ i, A i := by
  have hp : ∀ i, heirS A (eqGift k β τ) σ τ i + giverS A k (eqGift k β τ) β σ τ i =
      (1 + β) * heirS A (eqGift k β τ) σ τ i - eqGift k β τ i ^ 2 / (2 * k i) := fun i => by
    unfold giverS; ring
  simp_rw [hp]
  rw [sum_sub_distrib, ← mul_sum, budgetS]
  simp only [famTot, eqGift, bqN_eq_bq]
  rw [sum_add_distrib, sum_sub_distrib, mul_add, ← mul_sum]
  ring

noncomputable def tauN (β N : ℝ) : ℝ := -1 / (β * (1 - 1 / N))

theorem tauN_eq {β N : ℝ} (hβ : β ≠ 0) (hN : 1 < N) : tauN β N = -N / ((N - 1) * β) := by
  have : N - 1 ≠ 0 := by linarith
  have : N ≠ 0 := by linarith
  unfold tauN; field_simp

theorem theta_tauN {β N : ℝ} (hβ : β ≠ 0) (hN : 1 < N) : (1 - 1 / N) * tauN β N = -1 / β := by
  have : 1 - 1 / N ≠ 0 := by
    have : 1 / N < 1 := by rw [div_lt_one (by linarith)]; exact hN
    linarith
  unfold tauN; field_simp

theorem total_lt_strat [Nonempty ι] {A k : ι → ℝ} (hk : ∀ i, 0 ≤ k i) (hk1 : ∃ i, 0 < k i) {β : ℝ} (hβ : 0 < β)
    (hN : 1 < (Fintype.card ι : ℝ)) (σ σ' : ℝ) {τ : ℝ} (hτ : τ ≠ tauN β (Fintype.card ι)) :
    ∑ i, (heirS A (eqGift k β τ) σ τ i + giverS A k (eqGift k β τ) β σ τ i) <
      ∑ i, (heirS A (eqGift k β (tauN β (Fintype.card ι))) σ' (tauN β (Fintype.card ι)) i +
        giverS A k (eqGift k β (tauN β (Fintype.card ι))) β σ' (tauN β (Fintype.card ι)) i) := by
  rw [total_eq_strat, total_eq_strat, theta_tauN hβ.ne' hN]
  have hs : tauStar 1 1 β = -1 / β := (BenchmarkGapsII.tauStar_veil hβ).1
  have hθ : (1 - 1 / (Fintype.card ι : ℝ)) * τ ≠ -1 / β := by
    intro h
    apply hτ
    have hθ0 : 1 - 1 / (Fintype.card ι : ℝ) ≠ 0 := by
      have : 1 / (Fintype.card ι : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hN
      linarith
    have := theta_tauN hβ.ne' hN
    exact mul_left_cancel₀ hθ0 (h.trans this.symm)
  have : ∑ i, famTot 1 1 β (k i) ((1 - 1 / (Fintype.card ι : ℝ)) * τ) < ∑ i, famTot 1 1 β (k i) (-1 / β) := by
    obtain ⟨i0, hi0⟩ := hk1
    refine Finset.sum_lt_sum (fun i _ => hs ▸ BequestJoint.fam_le (hk i) hβ.ne') ⟨i0, mem_univ _, ?_⟩
    rw [← hs]
    exact BenchmarkGapsII.fam_lt hi0 hβ.ne' (hs ▸ hθ)
  linarith

theorem review_totals (σ : ℝ) :
    ∑ i : Fin 2, (heirS (fun _ => 0) (eqGift (fun _ => 1) 1 (-1)) σ (-1) i +
      giverS (fun _ => 0) (fun _ => 1) (eqGift (fun _ => 1) 1 (-1)) 1 σ (-1) i) = 15 / 4 ∧
    ∑ i : Fin 2, (heirS (fun _ => 0) (eqGift (fun _ => 1) 1 (-2)) σ (-2) i +
      giverS (fun _ => 0) (fun _ => 1) (eqGift (fun _ => 1) 1 (-2)) 1 σ (-2) i) = 4 ∧
    tauN 1 2 = -2 := by
  refine ⟨?_, ?_, by norm_num [tauN]⟩
  · rw [total_eq_strat]; simp [famTot, bq]; norm_num
  · rw [total_eq_strat]; simp [famTot, bq]; norm_num

end Equilibrium

section Transfers

variable {W : World} {C : Contract W} {ι : Type*} [Fintype ι]

theorem rate_not_justified_strat_of_sharesGain [Nonempty C.State] {ι : Type*} [Fintype ι] [Nonempty ι]
    {A k : ι → ℝ} (hk : ∀ i, 0 ≤ k i) (hk1 : ∃ i, 0 < k i) {β : ℝ} (hβ : 0 < β)
    (hN : 1 < (Fintype.card ι : ℝ)) {σ : ℝ → ℝ} {G : Finset W.Being} {inhL : ℝ → C.Law} {κ : C.State → ℝ}
    {τ : ℝ} (hS : Contract.SharesGain C G (inhL τ) (inhL (tauN β (Fintype.card ι))))
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s +
      ∑ i, (heirS A (eqGift k β τ) (σ τ) τ i + giverS A k (eqGift k β τ) β (σ τ) τ i))
    (hτ : τ ≠ tauN β (Fintype.card ι)) : ¬ C.Justified (inhL τ) :=
  hS.not_justified_of_total (fun s b hb => (hout _ _ s b hb).le) (htot τ) (htot _)
    (total_lt_strat hk hk1 hβ hN (σ τ) (σ _) hτ)

theorem rate_not_justified_strat [Nonempty C.State] [Nonempty ι] {A k : ι → ℝ} (hk : ∀ i, 0 ≤ k i)
    (hk1 : ∃ i, 0 < k i) {β : ℝ} (hβ : 0 < β) (hN : 1 < (Fintype.card ι : ℝ)) {σ : ℝ → ℝ} {G : Finset W.Being}
    {inhL : ℝ → C.Law} {κ : C.State → ℝ} (hT : Contract.Transfers C G)
    (hf : inhL (tauN β (Fintype.card ι)) ∈ C.feasible)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s +
      ∑ i, (heirS A (eqGift k β τ) (σ τ) τ i + giverS A k (eqGift k β τ) β (σ τ) τ i))
    {τ : ℝ} (hτ : τ ≠ tauN β (Fintype.card ι)) : ¬ C.Justified (inhL τ) :=
  rate_not_justified_strat_of_sharesGain hk hk1 hβ hN
    (hT.sharesGain hf fun s => by
      rw [htot τ s, htot _ s]
      linarith [total_lt_strat (A := A) hk hk1 hβ hN (σ τ) (σ (tauN β (Fintype.card ι))) hτ])
    hout htot hτ

end Transfers

section Alike

theorem alike_eq {θ A k β σ τ : ℝ} (hk : 0 ≤ k) :
    heirE θ A k A k β σ τ = heirW A k A k β σ (θ * τ) ∧ giverE θ A k A k β σ τ = giverW A k A k β σ (θ * τ) := by
  refine ⟨?_, ?_⟩
  · rw [BequestJoint.heirW_eq]; unfold heirE; ring
  · rw [BequestJoint.giverW_eq hk]; unfold giverE heirE; ring

theorem poorer_givers_strat {φ : ℝ → ℝ} (hφ : Chooser φ) {N A k β σ σ' cg ch τ : ℝ} (hβ : 0 < β) (hk : 0 < k)
    (hN : 1 < N) (hτ : τ < tauN β N)
    (hpoor : cg + giverE (1 - 1 / N) A k A k β σ' (tauN β N) ≤ ch + heirE (1 - 1 / N) A k A k β σ' (tauN β N)) :
    φ (cg + giverE (1 - 1 / N) A k A k β σ τ) + φ (ch + heirE (1 - 1 / N) A k A k β σ τ) ≤
      φ (cg + giverE (1 - 1 / N) A k A k β σ' (tauN β N)) + φ (ch + heirE (1 - 1 / N) A k A k β σ' (tauN β N)) ∧
    cg + giverE (1 - 1 / N) A k A k β σ τ + (ch + heirE (1 - 1 / N) A k A k β σ τ) <
      cg + giverE (1 - 1 / N) A k A k β σ' (tauN β N) + (ch + heirE (1 - 1 / N) A k A k β σ' (tauN β N)) := by
  have hθ : 0 < 1 - 1 / N := by
    have : 1 / N < 1 := by rw [div_lt_one (by linarith)]; exact hN
    linarith
  have ht := theta_tauN hβ.ne' hN
  obtain ⟨h1, h2⟩ := alike_eq (θ := 1 - 1 / N) (A := A) (β := β) (σ := σ) (τ := τ) hk.le
  obtain ⟨h3, h4⟩ := alike_eq (θ := 1 - 1 / N) (A := A) (β := β) (σ := σ') (τ := tauN β N) hk.le
  rw [ht] at h3 h4
  rw [h3, h4] at hpoor
  rw [h1, h2, h3, h4]
  have hlt : (1 - 1 / N) * τ < -1 / β := by rw [← ht]; exact mul_lt_mul_of_pos_left hτ hθ
  exact BequestJoint.poorer_givers hφ hβ hk hlt hpoor

end Alike

section Upper

noncomputable def tauUS (θ kmin kb : ℝ) : ℝ := (kb - kmin) / (θ * (2 * kb - (2 - θ) * kmin))

theorem tauUS_one (kmin kb : ℝ) : tauUS 1 kmin kb = tauU kmin kb := by
  unfold tauUS tauU; ring_nf

theorem tauUS_zero {θ kb : ℝ} (hθ : 0 < θ) (hk : 0 < kb) : tauUS θ 0 kb = 1 / (2 * θ) ∧ tauUS (1 / 2) 0 kb = 1 := by
  unfold tauUS
  constructor <;> field_simp <;> ring

theorem tauUS_mul {θ kmin kb : ℝ} (hθ : 0 < θ) (hD : 0 < 2 * kb - (2 - θ) * kmin) :
    θ * tauUS θ kmin kb * (2 * kb - (2 - θ) * kmin) = kb - kmin := by
  have hθD : θ * (2 * kb - (2 - θ) * kmin) ≠ 0 := mul_ne_zero hθ.ne' hD.ne'
  unfold tauUS
  calc θ * ((kb - kmin) / (θ * (2 * kb - (2 - θ) * kmin))) * (2 * kb - (2 - θ) * kmin)
      = (kb - kmin) * ((θ * (2 * kb - (2 - θ) * kmin)) / (θ * (2 * kb - (2 - θ) * kmin))) := by ring
    _ = kb - kmin := by rw [div_self hθD, mul_one]

theorem tauUS_le {θ kmin kb : ℝ} (hθ : 0 < θ) (h0 : 0 ≤ kmin) (hD : 0 < 2 * kb - (2 - θ) * kmin) :
    2 * θ * tauUS θ kmin kb ≤ 1 := by
  have e := tauUS_mul hθ hD
  have : 2 * θ * tauUS θ kmin kb * (2 * kb - (2 - θ) * kmin) ≤ 1 * (2 * kb - (2 - θ) * kmin) := by
    nlinarith
  exact le_of_mul_le_mul_right this hD

theorem above_tauUS {θ A k Ab kb β σ kmin τ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (h0 : 0 ≤ kmin)
    (hkm : kmin ≤ k) (hD : 0 < 2 * kb - (2 - θ) * kmin) (h1 : tauUS θ kmin kb < τ) (h2 : τ ≤ 1) :
    heirE θ A k Ab kb β σ τ < heirE θ A k Ab kb β σ (tauUS θ kmin kb) ∧
      giverE θ A k Ab kb β σ τ < giverE θ A k Ab kb β σ (tauUS θ kmin kb) := by
  have hu := tauUS_mul hθ hD
  have hle := tauUS_le hθ h0 hD
  set u := tauUS θ kmin kb
  set D := 2 * kb - (2 - θ) * kmin
  set s := u + τ
  have hθs : θ * s ≤ 1 / 2 + θ := by nlinarith
  have hgap : 0 < τ - u := by linarith

  have hcg : 0 ≤ 1 - s * θ + s * θ ^ 2 / 2 := by nlinarith
  have hBg : 0 < kb * (s * θ - 1) + k * (1 - s * θ + s * θ ^ 2 / 2) := by
    have e : kb * (s * θ - 1) + k * (1 - s * θ + s * θ ^ 2 / 2) =
        (τ - u) * θ * D / 2 + (k - kmin) * (1 - s * θ + s * θ ^ 2 / 2) := by
      simp only [s, D]; linear_combination hu
    rw [e]
    have := mul_pos (mul_pos hgap hθ) hD
    have := mul_nonneg (sub_nonneg.2 hkm) hcg
    linarith
  have hBh : 0 < kb * (θ * s - 1) + k * (1 + θ - θ * s) := by
    have e : kb * (θ * s - 1) + k * (1 + θ - θ * s) = kb * (s * θ - 1) + k * (1 - s * θ + s * θ ^ 2 / 2) +
        k * θ * (1 - s * θ / 2) := by ring
    rw [e]
    have : 0 ≤ k * θ * (1 - s * θ / 2) := by
      have : 0 ≤ k := h0.trans hkm
      have : 0 ≤ 1 - s * θ / 2 := by nlinarith
      positivity
    linarith
  constructor
  · have e : heirE θ A k Ab kb β σ u - heirE θ A k Ab kb β σ τ =
        β * (τ - u) * (kb * (θ * s - 1) + k * (1 + θ - θ * s)) := by
      unfold heirE; simp only [s]; ring
    have := mul_pos (mul_pos hβ hgap) hBh
    linarith
  · have e : giverE θ A k Ab kb β σ u - giverE θ A k Ab kb β σ τ =
        β ^ 2 * (τ - u) * (kb * (s * θ - 1) + k * (1 - s * θ + s * θ ^ 2 / 2)) := by
      unfold giverE heirE; simp only [s]; ring
    have := mul_pos (mul_pos (pow_pos hβ 2) hgap) hBg
    linarith

theorem undominatedS {θ A0 A1 k0 k1 Ab kb β σ τ τ' : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hk0 : 0 ≤ k0)
    (hD : 0 < 2 * kb - (2 - θ) * k0) (hkb : 0 < kb) (hk1 : kb ≤ k1) (hτu : τ ≤ tauUS θ k0 kb) (hτ' : τ' ≤ 1)
    (hne : τ' ≠ τ) :
    giverE θ A0 k0 Ab kb β σ τ' < giverE θ A0 k0 Ab kb β σ τ ∨
      heirE θ A1 k1 Ab kb β σ τ' < heirE θ A1 k1 Ab kb β σ τ := by
  have hu := tauUS_mul hθ hD
  have hle := tauUS_le hθ hk0 hD
  set u := tauUS θ k0 kb
  set D := 2 * kb - (2 - θ) * k0
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    set s := τ + τ'
    have e : giverE θ A0 k0 Ab kb β σ τ - giverE θ A0 k0 Ab kb β σ τ' =
        β ^ 2 * (τ' - τ) * ((s - 2 * u) * θ * D / 2) := by
      unfold giverE heirE; simp only [s, D]; linear_combination (β ^ 2 * (τ' - τ)) * hu
    have : 0 < β ^ 2 * (τ' - τ) * ((s - 2 * u) * θ * D / 2) := by
      have h3 : τ' - τ < 0 := by linarith
      have h4 : (s - 2 * u) * θ * D / 2 < 0 := by
        have : s - 2 * u < 0 := by simp only [s]; linarith
        have := mul_pos hθ hD
        nlinarith
      have := mul_pos (pow_pos hβ 2) (mul_pos_of_neg_of_neg h3 h4)
      linarith [this]
    linarith
  · right
    set s := τ + τ'
    have e : heirE θ A1 k1 Ab kb β σ τ - heirE θ A1 k1 Ab kb β σ τ' =
        β * (τ' - τ) * ((k1 - kb) * (1 + θ - θ * s) + kb * θ) := by
      unfold heirE; simp only [s]; ring
    have hθs : θ * s ≤ 1 / 2 + θ := by simp only [s]; nlinarith
    have : 0 < (k1 - kb) * (1 + θ - θ * s) + kb * θ := by
      have := mul_nonneg (sub_nonneg.2 hk1) (by linarith : (0 : ℝ) ≤ 1 + θ - θ * s)
      have := mul_pos hkb hθ
      linarith
    have := mul_pos (mul_pos hβ (by linarith : (0 : ℝ) < τ' - τ)) this
    linarith

variable {W : World} {C : Contract W} {ι : Type*}

theorem above_tauUS_not_justified [Nonempty C.State] {G : Finset W.Being} {inhL : ℝ → C.Law}
    {pos : W.Being → Bool × ι} {base : W.Being → ℝ} {A k : ι → ℝ} {θ Ab kb β σ kmin : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inhL τ) s b = base b +
      if (pos b).1 then heirE θ (A (pos b).2) (k (pos b).2) Ab kb β σ τ
      else giverE θ (A (pos b).2) (k (pos b).2) Ab kb β σ τ)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (h0 : 0 ≤ kmin) (hkm : ∀ i, kmin ≤ k i)
    (hD : 0 < 2 * kb - (2 - θ) * kmin) (hG : G.Nonempty)
    (hfeas : inhL (tauUS θ kmin kb) ∈ C.feasible) {τ : ℝ} (h1 : tauUS θ kmin kb < τ) (h2 : τ ≤ 1) :
    ¬ C.Justified (inhL τ) := by
  intro h
  obtain ⟨b0, hb0⟩ := hG
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  have hlt : ∀ s b, b ∈ G → C.welfare (inhL τ) s b < C.welfare (inhL (tauUS θ kmin kb)) s b := by
    intro s b hb
    have key := above_tauUS (A := A (pos b).2) (Ab := Ab) (σ := σ) hθ hθ1 hβ h0 (hkm (pos b).2) hD h1 h2
    rw [hin _ s b hb, hin _ s b hb]
    split_ifs
    · linarith [key.1]
    · linarith [key.2]
  refine h.efficient ⟨_, hfeas, fun s b => ?_, s0, b0, hlt s0 b0 hb0⟩
  by_cases hb : b ∈ G
  · exact (hlt s b hb).le
  · exact (hout _ _ s b hb).le

end Upper

end Lex.BequestFinite
